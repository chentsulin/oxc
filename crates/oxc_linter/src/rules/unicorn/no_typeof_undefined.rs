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
    /// variable that is not declared (commonly checked via `typeof foo === "undefined"`), or
    /// that is only declared with `declare`.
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
    /// Variables that are only declared with `declare` are ignored by default, because they may
    /// not exist at runtime:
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

        let Expression::UnaryExpression(unary_expr) = &bin_expr.left else {
            return;
        };

        if unary_expr.operator != UnaryOperator::Typeof {
            return;
        }

        if !bin_expr.right.is_specific_string_literal("undefined") {
            return;
        }

        let may_not_exist = may_not_exist(&unary_expr.argument, ctx);

        if !self.check_global_variables && may_not_exist {
            return;
        }

        if may_not_exist {
            ctx.diagnostic_with_suggestion(
                no_typeof_undefined_diagnostic(bin_expr.span),
                |fixer| generate_fix(fixer, node, bin_expr, unary_expr, operator, ctx),
            );
        } else {
            ctx.diagnostic_with_fix(no_typeof_undefined_diagnostic(bin_expr.span), |fixer| {
                generate_fix(fixer, node, bin_expr, unary_expr, operator, ctx)
            });
        }
    }

    fn from_configuration(value: serde_json::Value) -> Result<Self, serde_json::error::Error> {
        DefaultRuleConfig::<Self>::from_value(value).map(DefaultRuleConfig::into_inner)
    }
}

/// Whether `operand` is a variable that is not declared, or only with `declare`, which emits no code.
/// `typeof foo` is safe then, but `foo === undefined` can throw a `ReferenceError`.
fn may_not_exist(operand: &Expression, ctx: &LintContext) -> bool {
    let Expression::Identifier(ident) = operand.get_inner_expression() else {
        return false;
    };

    get_symbol_id_of_variable(ident, ctx)
        .is_none_or(|symbol_id| !ctx.scoping().has_runtime_declaration(symbol_id))
}

fn generate_fix<'a>(
    fixer: RuleFixer<'_, 'a>,
    node: &AstNode<'a>,
    bin_expr: &BinaryExpression<'a>,
    unary_expr: &UnaryExpression<'a>,
    operator: &str,
    ctx: &LintContext<'a>,
) -> RuleFix {
    const TYPEOF_LEN: u32 = 6;

    let typeof_end = unary_expr.span.start + TYPEOF_LEN;
    let left_end = unary_expr.span.end;
    let right_start = bin_expr.right.span().start;
    let original_operator = bin_expr.operator.as_str();

    let Some((operand_start, first_char)) = next_token(typeof_end, ctx) else {
        return fixer.noop();
    };
    let Some(operator_offset) =
        ctx.find_next_token_within(left_end, right_start, original_operator)
    else {
        return fixer.noop();
    };

    let comments = ctx.source_range(Span::new(typeof_end, operand_start)).trim_start();
    let operand = ctx.source_range(Span::new(operand_start, left_end));
    let (before_operator, after_operator) =
        ctx.source_range(Span::new(left_end, right_start)).split_at(operator_offset as usize);
    let after_operator = &after_operator[original_operator.len()..];
    let mut replacement =
        format!("{comments}{operand}{before_operator}{operator}{after_operator}undefined");

    let start = bin_expr.span.start;
    let parent = ctx
        .nodes()
        .ancestor_kinds(node.id())
        .find(|kind| matches!(kind, AstKind::ExpressionStatement(_)) || kind.span().start != start);
    let needs_parentheses = match parent {
        // These end at a line break.
        Some(
            AstKind::ReturnStatement(_) | AstKind::ThrowStatement(_) | AstKind::YieldExpression(_),
        ) => comments.contains(is_line_terminator),
        // These cannot start with a token that also starts a block or a declaration.
        Some(
            AstKind::ExpressionStatement(_)
            | AstKind::ExportDefaultDeclaration(_)
            | AstKind::ArrowFunctionExpression(_)
            | AstKind::ForStatement(_),
        ) => {
            let first_word = operand.split(|c| !is_identifier_part(c)).next().unwrap_or_default();
            first_char == '{' || matches!(first_word, "async" | "class" | "function" | "let")
        }
        _ => false,
    };
    if needs_parentheses {
        replacement = format!("({replacement})");
    }

    if (needs_parentheses || matches!(first_char, '[' | '(' | '/' | '`' | '+' | '-' | '<'))
        && could_be_asi_hazard(node, ctx)
    {
        replacement.insert(0, ';');
    }

    fixer.replace(bin_expr.span, replacement)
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
        (r"typeof a.b === `undefined`", None),
        (r#"declare let foo: unknown; typeof foo === "undefined";"#, None),
        (
            r#"declare var foo: unknown; declare var foo: unknown; typeof foo === "undefined";"#,
            None,
        ),
        (
            r#"declare const foo: unknown; function bar() { return typeof (foo) != "undefined"; }"#,
            None,
        ),
        (r#"declare const foo: unknown; typeof (foo as unknown) === "undefined";"#, None),
        (r#"declare const foo: unknown; typeof foo! === "undefined";"#, None),
        (r#"declare const foo: unknown; typeof (foo satisfies unknown) === "undefined";"#, None),
        (r#"declare const foo: <T,>() => T; typeof foo<string> === "undefined";"#, None),
        (
            r#"declare const Foo: unknown; function bar() { interface Foo {} return typeof Foo === "undefined"; }"#,
            None,
        ),
        (r#"interface Foo {} declare const Foo: unknown; typeof Foo === "undefined";"#, None),
        (r#"declare function foo(): void; typeof foo === "undefined";"#, None),
        (r#"declare class Foo {} typeof Foo === "undefined";"#, None),
        (r#"declare enum Foo { A } typeof Foo === "undefined";"#, None),
        (r#"declare namespace Foo { function bar(): void; } typeof Foo === "undefined";"#, None),
        (r#"typeof (foo as unknown) === "undefined";"#, None),
        (r#"typeof foo<string> === "undefined";"#, None),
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
        (r#"declare var foo: unknown; var foo: unknown; typeof foo === "undefined";"#, None),
        (r#"interface Foo {} const Foo = 1; typeof Foo === "undefined";"#, None),
        (
            r#"declare const foo: unknown; function bar(foo: unknown) { return typeof foo === "undefined"; }"#,
            None,
        ),
        (r#"declare const foo: { bar?: string }; typeof foo.bar === "undefined";"#, None),
        (
            r#"typeof (foo as unknown) === "undefined";"#,
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        (
            r#"declare const foo: unknown; typeof foo === "undefined";"#,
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
        ("foo\ntypeof [] === 'undefined';", "foo\n;[] === undefined;", None),
        ("foo\ntypeof (a ? b : c) === 'undefined';", "foo\n;(a ? b : c) === undefined;", None),
        ("foo\ntypeof /re/g === 'undefined';", "foo\n;/re/g === undefined;", None),
        ("foo\ntypeof /* a */ [] === 'undefined';", "foo\n;/* a */ [] === undefined;", None),
        ("foo;\ntypeof [] === 'undefined';", "foo;\n[] === undefined;", None),
        ("if (foo) typeof [] === 'undefined';", "if (foo) [] === undefined;", None),
        ("typeof {}.a === 'undefined';", "({}.a === undefined);", None),
        ("foo()\ntypeof {}.a === 'undefined';", "foo()\n;({}.a === undefined);", None),
        ("typeof function () {} === 'undefined';", "(function () {} === undefined);", None),
        (
            "typeof async function () {} === 'undefined';",
            "(async function () {} === undefined);",
            None,
        ),
        ("typeof class {}.a === 'undefined';", "(class {}.a === undefined);", None),
        (
            "const foo = () => typeof {}.a === 'undefined';",
            "const foo = () => ({}.a === undefined);",
            None,
        ),
        (
            "export default typeof function () {} === 'undefined';",
            "export default (function () {} === undefined);",
            None,
        ),
        (
            "function foo(a, b) { return typeof // comment\na === 'undefined' && b; }",
            "function foo(a, b) { return (// comment\na === undefined) && b; }",
            None,
        ),
        (
            "function foo(a) { throw typeof /* a\n*/ a === 'undefined'; }",
            "function foo(a) { throw (/* a\n*/ a === undefined); }",
            None,
        ),
        (
            "function* foo(a) { yield typeof // comment\na === 'undefined'; }",
            "function* foo(a) { yield (// comment\na === undefined); }",
            None,
        ),
        (
            "function foo(a) { return typeof\na === 'undefined'; }",
            "function foo(a) { return a === undefined; }",
            None,
        ),
        ("typeof a.b /* a */ == /* b */ 'undefined'", "a.b /* a */ === /* b */ undefined", None),
        (
            "function foo(): void; function foo() {} typeof foo === 'undefined';",
            "function foo(): void; function foo() {} foo === undefined;",
            None,
        ),
        (
            r#"declare const foo: unknown; typeof foo === "undefined";"#,
            r"declare const foo: unknown; foo === undefined;",
            Some(serde_json::json!([{ "checkGlobalVariables": true }])),
        ),
        ("const foo = typeof {}.a === 'undefined';", "const foo = {}.a === undefined;", None),
        (
            "foo(typeof // comment\na.b === 'undefined');",
            "foo(// comment\na.b === undefined);",
            None,
        ),
        (
            "function foo(a) { return (typeof // comment\na === 'undefined'); }",
            "function foo(a) { return (// comment\na === undefined); }",
            None,
        ),
    ];

    Tester::new(NoTypeofUndefined::NAME, NoTypeofUndefined::PLUGIN, pass, fail)
        .expect_fix(fix)
        .test_and_snapshot();
}
