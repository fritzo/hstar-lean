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
theorems. Relating that interpretation to this translation, or developing
a translation that uses A to bind nested quantifiers, is a separate
question.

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

## Review

```sh
lake build Hstar.SystemF.Substitution
lake env leanchecker --fresh Hstar.SystemF.Substitution
lake test
```

The theorem statements and their axiom lists are pinned in
[Test/Headlines.lean](../Test/Headlines.lean).
