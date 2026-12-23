use schemars::JsonSchema;
use serde::Deserialize;

use oxc_ast::{
    AstKind,
    ast::{BinaryExpression, Expression, UnaryExpression},
};
use oxc_diagnostics::OxcDiagnostic;
use oxc_macros::declare_oxc_lint;
use oxc_span::{GetSpan, Span};
use oxc_syntax::{
    identifier::is_identifier_part,
    line_terminator::is_line_terminator,
    operator::{BinaryOperator, UnaryOperator},
    symbol::{SymbolFlags, SymbolId},
};

use crate::{
    AstNode,
    ast_util::{could_be_asi_hazard, get_symbol_id_of_variable, next_token},
    context::LintContext,
    fixer::{RuleFix, RuleFixer},
    rule::{DefaultRuleConfig, Rule},
};

fn no_typeof_undefined_diagnostic(span: Span) -> OxcDiagnostic {
    OxcDiagnostic::warn("Compare with `undefined` directly instead of using `typeof`.")
        .with_label(span)
}

#[derive(Debug, Default, Clone, JsonSchema, Deserialize)]
#[serde(rename_all = "camelCase", default, deny_unknown_fields)]
pub struct NoTypeofUndefined {
    /// If set to `true`, also report `typeof x === "undefined"` when `x` may be a global
    /// variable that is not declared (commonly checked via `typeof foo === "undefined"`).
    check_global_variables: bool,
}

declare_oxc_lint!(
    /// ### What it does
    ///
    /// Disallow `typeof` comparisons with `undefined`.
    ///
    /// ### Why is this bad?
    ///
    /// Checking if a value is `undefined` by using `typeof value === 'undefined'` is needlessly verbose. It's generally better to compare against `undefined` directly. The only time `typeof` is needed is when a global variable potentially does not exists, in which case, using `globalThis.value === undefined` may be better.
    ///
    /// ### Examples
    ///
    /// Examples of **incorrect** code for this rule:
    /// ```javascript
    /// typeof foo === 'undefined';
    /// ```
    ///
    /// Examples of **correct** code for this rule:
    /// ```javascript
    /// foo === undefined;
    /// ```
    ///
    /// Variables that are only declared with `declare` are ignored, because they may not exist
    /// at runtime:
    /// ```typescript
    /// declare const __DEV__: boolean;
    /// typeof __DEV__ === 'undefined';
    /// ```
    NoTypeofUndefined,
    unicorn,
    pedantic,
    recommended,
    fix_or_suggestion,
    config = NoTypeofUndefined,
    version = "0.0.18",
    short_description = "Disallow `typeof` comparisons with `undefined`.",
);

impl Rule for NoTypeofUndefined {
    fn run<'a>(&self, node: &AstNode<'a>, ctx: &LintContext<'a>) {
        let AstKind::BinaryExpression(bin_expr) = node.kind() else {
            return;
        };

        let operator = match bin_expr.operator {
            BinaryOperator::StrictEquality | BinaryOperator::Equality => "===",
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => "!==",
            _ => return,
        };

        let Expression::UnaryExpression(unary_expr) = bin_expr.left.without_parentheses() else {
            return;
        };

        if unary_expr.operator != UnaryOperator::Typeof {
            return;
        }

        if !is_undefined_string(bin_expr.right.without_parentheses()) {
            return;
        }

        let binding = operand_binding(&unary_expr.argument, ctx);
        if binding == OperandBinding::Ambient
            || (binding == OperandBinding::Global && !self.check_global_variables)
        {
            return;
        }

        let typeof_span = Span::sized(unary_expr.span.start, TYPEOF_LEN);
        let diagnostic = no_typeof_undefined_diagnostic(typeof_span);
        let Some((operand_start, operand_first_char)) = next_token(typeof_span.end, ctx) else {
            return;
        };
        let keyword_parent = ctx
            .source_range(Span::new(typeof_span.end, operand_start))
            .contains(is_line_terminator)
            .then(|| keyword_argument_parent(node, unary_expr, ctx))
            .flatten();

        // No fix, because `yield` followed by a line break yields `undefined`.
        // <https://github.com/sindresorhus/eslint-plugin-unicorn/blob/624467c6b86eb9e1ccfcce3ac690d9ee2ebd8dbe/rules/no-typeof-undefined.js#L135-L140>
        if matches!(keyword_parent, Some(AstKind::YieldExpression(_))) {
            ctx.diagnostic(diagnostic);
            return;
        }

        let fix = |fixer: RuleFixer<'_, 'a>| {
            generate_fix(
                fixer,
                node,
                bin_expr,
                unary_expr,
                operator,
                operand_first_char,
                keyword_parent,
                ctx,
            )
        };

        if binding == OperandBinding::Global {
            ctx.diagnostic_with_suggestion(diagnostic, fix);
        } else {
            ctx.diagnostic_with_fix(diagnostic, fix);
        }
    }

    fn from_configuration(value: serde_json::Value) -> Result<Self, serde_json::error::Error> {
        DefaultRuleConfig::<Self>::from_value(value).map(DefaultRuleConfig::into_inner)
    }
}

const TYPEOF_LEN: u32 = 6;

/// <https://github.com/sindresorhus/eslint-plugin-unicorn/blob/624467c6b86eb9e1ccfcce3ac690d9ee2ebd8dbe/rules/ast/literal.js#L16-L27>
fn is_undefined_string(expr: &Expression) -> bool {
    match expr {
        Expression::StringLiteral(literal) => literal.value == "undefined",
        Expression::TemplateLiteral(template) => {
            template.single_quasi().is_some_and(|value| value == "undefined")
        }
        _ => false,
    }
}

/// <https://github.com/sindresorhus/eslint-plugin-unicorn/blob/624467c6b86eb9e1ccfcce3ac690d9ee2ebd8dbe/rules/no-typeof-undefined.js#L42-L56>
#[derive(Clone, Copy, PartialEq, Eq)]
enum OperandBinding {
    Local,
    Global,
    Ambient,
}

fn operand_binding(operand: &Expression, ctx: &LintContext) -> OperandBinding {
    let Expression::Identifier(ident) = operand.get_inner_expression() else {
        return OperandBinding::Local;
    };

    match get_symbol_id_of_variable(ident, ctx) {
        None => OperandBinding::Global,
        Some(symbol_id) if is_ambient_variable(symbol_id, ctx) => OperandBinding::Ambient,
        Some(_) => OperandBinding::Local,
    }
}

/// `declare const foo: unknown` emits no code, so `foo` may not exist at runtime. `typeof foo` is
/// safe then, but `foo === undefined` throws a `ReferenceError`.
///
/// <https://github.com/sindresorhus/eslint-plugin-unicorn/blob/624467c6b86eb9e1ccfcce3ac690d9ee2ebd8dbe/rules/no-typeof-undefined.js#L26-L40>
fn is_ambient_variable(symbol_id: SymbolId, ctx: &LintContext) -> bool {
    const TYPE_ONLY: SymbolFlags =
        SymbolFlags::Interface.union(SymbolFlags::TypeAlias).union(SymbolFlags::TypeParameter);

    let scoping = ctx.scoping();
    let redeclarations = scoping.symbol_redeclarations(symbol_id);
    if redeclarations.is_empty() {
        return scoping.symbol_flags(symbol_id).is_ambient();
    }

    redeclarations.iter().any(|declaration| declaration.flags.is_ambient())
        && redeclarations.iter().all(|declaration| {
            declaration.flags.is_ambient() || declaration.flags.intersects(TYPE_ONLY)
        })
}

/// The `return`, `throw` or `yield` whose unparenthesized argument starts with `typeof`.
///
/// <https://github.com/sindresorhus/eslint-plugin-unicorn/blob/624467c6b86eb9e1ccfcce3ac690d9ee2ebd8dbe/rules/utils/get-unparenthesized-keyword-argument-parent.js#L12-L35>
fn keyword_argument_parent<'a>(
    node: &AstNode<'a>,
    unary_expr: &UnaryExpression<'a>,
    ctx: &LintContext<'a>,
) -> Option<AstKind<'a>> {
    let start = unary_expr.span.start;
    if node.span().start != start {
        return None;
    }

    let parent = ctx.nodes().ancestor_kinds(node.id()).find(|kind| kind.span().start != start)?;
    match parent {
        AstKind::ReturnStatement(_) | AstKind::ThrowStatement(_) => Some(parent),
        AstKind::YieldExpression(yield_expr) if !yield_expr.delegate => Some(parent),
        _ => None,
    }
}

/// Whether the operand would be parsed as a block or a declaration without the `typeof` in front.
///
/// <https://github.com/sindresorhus/eslint-plugin-unicorn/blob/624467c6b86eb9e1ccfcce3ac690d9ee2ebd8dbe/rules/utils/should-add-parentheses-to-expression-statement-expression.js#L4-L78>
fn needs_parentheses<'a>(
    node: &AstNode<'a>,
    unary_expr: &UnaryExpression<'a>,
    ctx: &LintContext<'a>,
) -> bool {
    let start = unary_expr.span.start;
    if node.span().start != start {
        return false;
    }

    let operand_span = unary_expr.argument.span();
    let text = ctx.source_range(operand_span);
    let is_brace = text.starts_with('{');
    let word = text.split(|c| !is_identifier_part(c)).next().unwrap_or_default();
    #[expect(clippy::cast_possible_truncation)]
    let word_end = operand_span.start + word.len() as u32;
    let is_followed_by = |c| next_token(word_end, ctx).is_some_and(|(_, next)| next == c);
    let is_class_or_function =
        matches!(word, "class" | "function") || (word == "async" && is_followed_by('f'));
    let is_let = word == "let" && is_followed_by('[');
    if !is_brace && !is_class_or_function && !is_let {
        return false;
    }

    for kind in ctx.nodes().ancestor_kinds(node.id()) {
        match kind {
            AstKind::ArrowFunctionExpression(_) => return is_brace,
            AstKind::ExportDefaultDeclaration(_) => return is_class_or_function,
            AstKind::ForStatement(for_stmt) => {
                return is_let
                    && for_stmt.init.as_ref().is_some_and(|init| init.span().start == start);
            }
            _ if kind.span().start != start => return false,
            AstKind::ExpressionStatement(_) => return true,
            _ => {}
        }
    }
    false
}

/// <https://github.com/sindresorhus/eslint-plugin-unicorn/blob/624467c6b86eb9e1ccfcce3ac690d9ee2ebd8dbe/rules/no-typeof-undefined.js#L94-L127>
#[expect(clippy::too_many_arguments)]
fn generate_fix<'a>(
    fixer: RuleFixer<'_, 'a>,
    node: &AstNode<'a>,
    bin_expr: &BinaryExpression<'a>,
    unary_expr: &UnaryExpression<'a>,
    operator: &'static str,
    operand_first_char: char,
    keyword_parent: Option<AstKind<'a>>,
    ctx: &LintContext<'a>,
) -> RuleFix {
    let fixer = fixer.for_multifix();
    let mut fix = fixer.new_fix_with_capacity(6);

    let typeof_end = unary_expr.span.start + TYPEOF_LEN;
    let after_typeof = ctx.source_range(Span::new(typeof_end, unary_expr.span.end));
    #[expect(clippy::cast_possible_truncation)]
    let spaces = (after_typeof.len() - after_typeof.trim_start().len()) as u32;
    fix.push(fixer.delete_range(Span::new(unary_expr.span.start, typeof_end + spaces)));

    let original_operator = bin_expr.operator.as_str();
    let left_end = bin_expr.left.span().end;
    if original_operator != operator
        && let Some(offset) =
            ctx.find_next_token_within(left_end, bin_expr.right.span().start, original_operator)
    {
        #[expect(clippy::cast_possible_truncation)]
        let operator_span = Span::sized(left_end + offset, original_operator.len() as u32);
        fix.push(fixer.replace(operator_span, operator));
    }

    fix.push(fixer.replace(bin_expr.right.without_parentheses().span(), "undefined"));

    let needs_parentheses = needs_parentheses(node, unary_expr, ctx);
    if needs_parentheses {
        fix.push(fixer.insert_text_before(&unary_expr.argument, "("));
        fix.push(fixer.insert_text_after(&unary_expr.argument, ")"));
    }

    let keyword = match keyword_parent {
        Some(AstKind::ReturnStatement(stmt)) => Some((stmt.span, "return")),
        Some(AstKind::ThrowStatement(stmt)) => Some((stmt.span, "throw")),
        _ => None,
    };
    if let Some((span, keyword)) = keyword {
        #[expect(clippy::cast_possible_truncation)]
        let keyword_span = Span::sized(span.start, keyword.len() as u32);
        let end = if ctx.source_range(span).ends_with(';') { span.end - 1 } else { span.end };
        fix.push(fixer.insert_text_after_range(keyword_span, " ("));
        fix.push(fixer.insert_text_before_range(Span::empty(end), ")"));
    } else if (needs_parentheses
        || matches!(operand_first_char, '[' | '(' | '/' | '`' | '+' | '-' | '.' | '<'))
        && could_be_asi_hazard(node, ctx)
    {
        fix.push(fixer.insert_text_before_range(bin_expr.span, ";"));
    }

    fix.with_message(format!("Switch to `… {operator} undefined`."))
}

#[test]
fn test() {
    use crate::tester::Tester;

    let pass = vec![
        (r"typeof a.b", None),
        (r#"typeof a.b > "undefined""#, None),
        (r#"a.b === "undefined""#, None),
        (r#"void a.b === "undefined""#, None),
        (r#"+a.b === "undefined""#, None),
        (r#"++a.b === "undefined""#, None),
        (r#"a.b++ === "undefined""#, None),
        (r"foo === undefined", None),
        (r#"typeof a.b === "string""#, None),
        (r#"typeof foo === "undefined""#, None),
        (r#"foo = 2; typeof foo === "undefined""#, None),
        (r#"/* globals foo: readonly */ typeof foo === "undefined""#, None),
        (r#"/* globals globalThis: readonly */ typeof globalThis === "undefined""#, None),
        (r#""undefined" === typeof a.b"#, None),
        (r#"const UNDEFINED = "undefined"; typeof a.b === UNDEFINED"#, None),
        (r"function foo(value) { return typeof value === `undef${suffix}`; }", None),
        (r"function foo(value) { return typeof value === tag`undefined`; }", None),
        (r"function parse() { switch (typeof value === 'undefined') {} }", None),
        (r#"declare let foo: unknown; typeof foo === "undefined";"#, None),
        (r#"declare var foo: unknown; typeof foo == "undefined";"#, None),
        (
            r#"declare const foo: unknown; function bar() { return typeof (foo) != "undefined"; }"#,
            None,
        ),
        (
            r#"declare var foo: unknown; declare var foo: unknown; typeof foo === "undefined";"#,
            None,
        ),
        (r#"declare const foo: unknown; typeof (foo as unknown) === "undefined";"#, None),
        (r#"declare const foo: unknown; typeof foo! === "undefined";"#, None),
        (r#"declare const foo: unknown; typeof (foo satisfies unknown) === "undefined";"#, None),
        (r#"declare const foo: unknown; typeof ((foo as unknown)!) === "undefined";"#, None),
        (r#"declare const foo: <T,>() => T; typeof foo<string> === "undefined";"#, None),
        (
            r#"declare const Foo: unknown; function bar() { interface Foo {} return typeof Foo === "undefined"; }"#,
            None,
        ),
        (
            r#"declare const foo: unknown; @((typeof foo === "undefined") ? decorator : decorator) class Foo {}"#,
            None,
        ),
        (r#"interface Foo {} declare const Foo: unknown; typeof Foo === "undefined";"#, None),
        (r#"declare function feature(): void; typeof feature === "undefined";"#, None),
        (r#"declare class Feature {} typeof Feature === "undefined";"#, None),
        (r#"declare enum Feature { Available } typeof Feature === "undefined";"#, None),
        (
            r#"declare namespace Feature { function start(): void; } typeof Feature === "undefined";"#,
            None,
        ),
        (
            r#"declare const foo: unknown; typeof foo === "undefined";"#,
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        (r#"typeof (undefinedVariableIdentifier as unknown) === "undefined";"#, None),
        (r#"typeof undefinedVariableIdentifier<string> === "undefined";"#, None),
        (r#"function bar() { interface missing {} return typeof missing === "undefined"; }"#, None),
    ];

    let fail = vec![
        (r#"typeof a.b === "undefined""#, None),
        (r#"typeof a.b !== "undefined""#, None),
        (r#"typeof a.b == "undefined""#, None),
        (r#"typeof a.b != "undefined""#, None),
        (r"typeof a.b == 'undefined'", None),
        (r#"let foo; typeof foo === "undefined""#, None),
        (r#"const foo = 1; typeof foo === "undefined""#, None),
        (r#"var foo; typeof foo === "undefined""#, None),
        (r#"var foo; var foo; typeof foo === "undefined""#, None),
        (r#"for (const foo of bar) typeof foo === "undefined";"#, None),
        (r#"function foo() {typeof foo === "undefined"}"#, None),
        (r#"function foo(bar) {typeof bar === "undefined"}"#, None),
        (r#"function foo({bar}) {typeof bar === "undefined"}"#, None),
        (r#"function foo([bar]) {typeof bar === "undefined"}"#, None),
        (r#"typeof foo.bar === "undefined""#, None),
        (
            r#"let foo; typeof foo === "undefined""#,
            Some(serde_json::json!([{ "checkGlobalVariables": false }])),
        ),
        (
            r#"typeof foo === "undefined""#,
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        (r"typeof a.b === `undefined`", None),
        (r#"declare var foo: unknown; var foo: unknown; typeof foo === "undefined";"#, None),
        (r#"interface Foo {} const Foo = 1; typeof Foo === "undefined";"#, None),
        (r#"import foo from "foo"; typeof foo === "undefined";"#, None),
        (r#"declare const foo: { bar?: string }; typeof foo.bar === "undefined";"#, None),
        (
            r#"declare const foo: unknown; function bar(foo: unknown) { return typeof (foo as unknown) === "undefined"; }"#,
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        (
            r#"typeof (undefinedVariableIdentifier as unknown) === "undefined";"#,
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        (
            r#"function bar() { interface missing {} return typeof missing === "undefined"; }"#,
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        ("function* check(value) { yield typeof // keep\nvalue === 'undefined'; }", None),
        (
            "function* check(value, ready) { yield typeof /* keep\n*/ value === 'undefined' && ready; }",
            None,
        ),
        (
            "function* check() { yield typeof // keep\nmissing === 'undefined'; }",
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
    ];

    let fix = vec![
        (r#"typeof a.b === "undefined""#, r"a.b === undefined", None),
        (r#"typeof a.b !== "undefined""#, r"a.b !== undefined", None),
        (r#"typeof a.b == "undefined""#, r"a.b === undefined", None),
        (r#"typeof a.b != "undefined""#, r"a.b !== undefined", None),
        (r"typeof a.b == 'undefined'", r"a.b === undefined", None),
        (r#"let foo; typeof foo === "undefined""#, r"let foo; foo === undefined", None),
        (r#"const foo = 1; typeof foo === "undefined""#, r"const foo = 1; foo === undefined", None),
        (r#"var foo; typeof foo === "undefined""#, r"var foo; foo === undefined", None),
        (r#"typeof foo.bar === "undefined""#, r"foo.bar === undefined", None),
        (
            r#"typeof foo === "undefined""#,
            r"foo === undefined",
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        (r"typeof a.b === `undefined`", r"a.b === undefined", None),
        (
            r"function foo(value) { return typeof value === `undef\u0069ned`; }",
            r"function foo(value) { return value === undefined; }",
            None,
        ),
        (r#"(typeof a.b) == ("undefined")"#, r"(a.b) === (undefined)", None),
        ("typeof a.b /* a */ == /* b */ 'undefined'", "a.b /* a */ === /* b */ undefined", None),
        ("foo\ntypeof [] === 'undefined';", "foo\n;[] === undefined;", None),
        ("foo\ntypeof (a ? b : c) === 'undefined';", "foo\n;(a ? b : c) === undefined;", None),
        ("foo\ntypeof /re/g === 'undefined';", "foo\n;/re/g === undefined;", None),
        ("foo;\ntypeof [] === 'undefined';", "foo;\n[] === undefined;", None),
        ("if (foo) typeof [] === 'undefined';", "if (foo) [] === undefined;", None),
        (
            "function a() { return typeof // comment\na.b === 'undefined'; }",
            "function a() { return ( // comment\na.b === undefined); }",
            None,
        ),
        (
            "function a() { return typeof\na.b === 'undefined' }",
            "function a() { return ( a.b === undefined) }",
            None,
        ),
        (
            "function a() { return (typeof // comment\na.b === 'undefined'); }",
            "function a() { return (// comment\na.b === undefined); }",
            None,
        ),
        (
            "function a() { return (typeof // comment\na.b) === 'undefined'; }",
            "function a() { return (// comment\na.b) === undefined; }",
            None,
        ),
        (
            "function a(b, c) { throw typeof /* keep\n*/ b === 'undefined' && c; }",
            "function a(b, c) { throw ( /* keep\n*/ b === undefined && c); }",
            None,
        ),
        (
            "function* a(b) { yield (typeof // keep\nb === 'undefined'); }",
            "function* a(b) { yield (// keep\nb === undefined); }",
            None,
        ),
        (
            "function* a(b) { yield* typeof // keep\nb === 'undefined'; }",
            "function* a(b) { yield* // keep\nb === undefined; }",
            None,
        ),
        (
            "function* a(b) { yield typeof b === 'undefined'; }",
            "function* a(b) { yield b === undefined; }",
            None,
        ),
        (
            "typeof { value: undefined }.value === 'undefined';",
            "({ value: undefined }.value) === undefined;",
            None,
        ),
        ("typeof function () {} === 'undefined';", "(function () {}) === undefined;", None),
        (
            "typeof async function () {} === 'undefined';",
            "(async function () {}) === undefined;",
            None,
        ),
        ("typeof class {} === 'undefined';", "(class {}) === undefined;", None),
        ("setup()\ntypeof {}.value === 'undefined';", "setup()\n;({}.value) === undefined;", None),
        (
            "const value = typeof {}.value === 'undefined';",
            "const value = {}.value === undefined;",
            None,
        ),
        (
            "const read = () => typeof {}.value === 'undefined';",
            "const read = () => ({}.value) === undefined;",
            None,
        ),
        (
            "const read = () => typeof function () {} === 'undefined';",
            "const read = () => function () {} === undefined;",
            None,
        ),
        (
            "export default typeof function () {} === 'undefined';",
            "export default (function () {}) === undefined;",
            None,
        ),
        (
            "export default typeof {}.value === 'undefined';",
            "export default {}.value === undefined;",
            None,
        ),
        ("(typeof {}.value) === 'undefined';", "({}.value) === undefined;", None),
        ("typeof ({}.value) === 'undefined';", "({}.value) === undefined;", None),
        ("typeof /* keep */{}.value === 'undefined';", "/* keep */({}.value) === undefined;", None),
        (
            "function feature(): void; function feature() {} typeof feature === 'undefined';",
            "function feature(): void; function feature() {} feature === undefined;",
            None,
        ),
    ];

    Tester::new(NoTypeofUndefined::NAME, NoTypeofUndefined::PLUGIN, pass, fail)
        .expect_fix(fix)
        .test_and_snapshot();
}
