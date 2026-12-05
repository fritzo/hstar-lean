# Cast insertion for System F

System F is the explicitly typed polymorphic lambda calculus. The source
has type variables, arrows, and universal quantification, and it has
separate term abstraction and type abstraction. The compiler in
[Hstar.SystemF](../Hstar/SystemF.lean) emits finite SKJ terms, built from
the combinators S and K, the binary join combinator J, and application.
The target equality is contextual equality in the concrete observation
quotient of the untyped calculus.

## Translation

A closure is an extensive idempotent function. Its inhabitants are its
fixed points. Let V be the least-closure operator, so the inhabitants of
V are exactly the closures. A type variable at runtime holds such a
closure. Write `[S]` for the translation of a source type S and `[M]`
for the translation of a source term M. Application is juxtaposition.

- A type variable translates to its corresponding target variable.
- The arrow type from S to T translates to the cast sending a function
  f to `lambda x. [T] (f ([S] x))`.
- The universal type `forall a. T` translates to the cast sending f to
  `lambda x. [T](a := V x) (f (V x))`. The notation `(a := V x)`
  specifies the type environment for T.
- A term variable translates to its corresponding target variable. In a
  term abstraction with a domain S, each occurrence of the newly bound
  variable uses `[S] x`, where x is the raw target argument. In a type
  abstraction, each use of the bound type argument uses `V x`.
- Term application applies the compiled function to the compiled
  argument. Type instantiation applies it to the compiled type.

The `Ty.compile` and `Tm.compile` functions build scoped expressions.
They eliminate the binders with the existing verified bracket abstraction.
`Tm.denote_closedTerm` identifies the closed compiler output with its
denotation. `Ty.denote_instantiate` proves the type-substitution equation,
including substitution under quantifiers.

## Typing soundness

`Ty.isClosure_denote` proves that every type denotes a closure in a
closure-valued environment. It applies equally to outer quantifiers and
quantifiers inside arrow domains. `HasType.sound` says that in any such
environment, if every free term variable is fixed by its declared type
cast, the result of compilation is fixed by its result type cast. The
closed case is `HasType.sound_closed`.

In the abstraction cases, the input cast puts any raw argument in the
environment demanded by the induction hypothesis. Idempotence allows
the type cast to supply that same argument again. Elimination uses
fixedness of the function and the argument. Type elimination also uses
the type-substitution equation.

This is explicit closure passing through V. The paper's A binder for
retraction–section pairs has its own type interpretation and readback
theorems. For nested pair binding, see the partial type interpretation and
erasure counterexample below.

## Substitution and conversion

`Tm.denote_subst` proves that simultaneous, capture-avoiding substitution
for type and term variables commutes with denotation. The proof applies
even inside the casts inserted by compilation. Term beta replaces
application of a term abstraction with substitution of its argument.
`Tm.denote_beta` uses fixedness of the argument at the declared domain to
remove the input cast. `Tm.denote_typeBeta` uses closure of the compiled
type in the same way. For eta, `Tm.denote_eta` and `Tm.denote_typeEta`
show that expanding a function or polymorphic value by abstracting and
immediately applying it to a fresh variable preserves its denotation.
Those equations use fixedness at the arrow or universal type.
`HasType.sound` supplies these fixedness hypotheses for typed terms.

`Examples.identitySelfApplication_typed` checks the polymorphic identity
instantiated at its own type and applied to itself. The instantiated
function type has a quantifier on each side of the arrow.
`Examples.identitySelfApplication_denote` proves equality of the two
actual compiled closed terms in contextual semantics.

## Pair quantification under arrows

`Hstar.SystemF.PairTypes` compiles type casts directly using A, the
binder over pairs `(r, s)` with `r` after `s` observationally below the
identity `I`. At a variable, the positive action is the retraction
`r` and the negative action is the section `s`. An arrow reverses
polarity in its domain. At a quantifier, A binds a fresh pair with its
retraction in the result polarity of the body. The body retains the
ambient polarity for references to outer variables.

`Ty.BindsResult` asks that at every quantifier, following arrow
codomains in its body reaches its own bound variable or another
quantifier. This makes the outer instance preserve binary joins at the
packed witnesses. `Hereditary.aBind_comp_le_of_joinPairs` uses each
trace of the inner instance under one shared assignment.
`Ty.action_comp_le` then bounds two successive actions by the action
at their pointwise composite, reversing the order at negative polarity.
With closure-valued free actions, `Ty.isClosure_action` proves
extensivity and idempotence. For closed types `Ty.denote_closedPairCast`
checks a finite term, and `Ty.denote_closedPairCast_arr` identifies
the arrow cast with the hereditary arrow of the two closed casts.

For example, `PairExamples.rankTwo_cast_isClosure` applies to
`∀β. (∀α. (β → α) → α) → β`. The inner quantifier occurs in a
domain and its body uses the outer variable β. A well-typed term at
this type instantiates its argument `g` at β and applies it to the
identity. The uncast erasure `λg. g I` fails fixedness
(`PairExamples.eliminateErased_not_fixed`). Instantiate the outer
binder with the identity pair and the inner binder with the pair
that boxes a value and unboxes it by applying the box to `I`. On the
test input `λf. f (f BOT)`, erasure yields divergence `BOT`. The
pair instance gives at least a box containing `BOT`, which can be
observed with a selector that ignores its payload.

The explicit type-passing quantifier also needs its input cast in
general. Replacing V by `I` in the type-passing interpretation of
`∀α. α` gives `λf x. x (f x)`. This fails extensivity at the
greatest behavior `TOP` and argument `BOT`
(`PairExamples.identity_domain_not_closure`).

The general criterion does not cover quantified bodies ending in a
free variable. An exact rule handles one such family.
`Ty.action_all_var_arr` reduces either action of `∀α. α → B`, with
α absent from B, to the arrow from TOP to the corresponding action
of B. Thus `∀β. (∀α. α → β) → β` is a closure too
(`PairExamples.freeResultRankTwo_cast_isClosure`). The same rule
identifies a limit of the method. Join preservation of that inner
action is equivalent to join preservation of the result action, which
can be an outer section
(`Ty.action_all_var_arr_preservesJoin_iff`).
General closure, a type-instantiation law, a sound term translation for
the pair interpretation, and typed readback remain open.

## Review

```sh
lake build Hstar.SystemF.Substitution
lake env leanchecker --fresh Hstar.SystemF.Substitution
lake env leanchecker --fresh Hstar.SystemF.PairTypes
lake test
```

The theorem statements and their axiom lists are pinned in
[Test/Headlines.lean](../Test/Headlines.lean).
