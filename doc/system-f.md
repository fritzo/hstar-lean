# System F casts and numerical certificates

System F is the explicitly typed polymorphic lambda calculus. The source
has type variables, arrows, and universal quantification, and it has
separate term abstraction and type abstraction. The compiler in
[Hstar.SystemF](../Hstar/SystemF.lean) emits finite SKJ terms, built from
the combinators S and K, the binary join combinator J, and application.
The target equality is contextual equality in the concrete observation
quotient of the untyped calculus.

There are two translations. The cast compiler below proves fixed-point
properties. The [relational compiler](#numerical-certificates) erases
type arguments and certifies totality on numeral inputs.

## Cast insertion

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

## Numerical certificates

The erased compiler proves that a program from Church numerals to Church
numerals returns a unique finite numeral on every finite input. All theorem
names here are in `Hstar.SystemF.Certificate`.

[Certificate.lean](../Hstar/SystemF/Certificate.lean) uses a single
environment of nested pairs with the newest variable first. The six
constructors of `Derives` select the head, drop a head, bind a term
argument, apply two programs in a shared environment, generalize a type
or specialize a type. The last two leave the program unchanged. The
theorem `translate` builds this derivation from a typing proof.
`Derives.sound` interprets each type variable by an arbitrary binary
relation on behaviors. For the iterator type
`forall X. (X -> X) -> X -> X`, `natural_iff` identifies the relation
exactly with pairs of identical Church numerals. The two experiments
in `orbit` have a common iteration count. Fixing one to Scott successor
and zero determines that count independently of the other experiment.

[Totality.lean](../Hstar/SystemF/Totality.lean) converts between Church
and Scott numerals. Let C be the Scott natural cast, P its test, T their
composition P after C, and H(f) the function sending x to T x (f (C x)).
The theorem `numeric_iff` says that a pure f preserves Scott numerals
exactly when H(C after f) = H(f) and H(P after f) = T. The theorem
`compiled_equations` provides both equalities from a source typing proof.
`Derives.transfer` permits a certified transformation of numerical maps
to act on any pure input satisfying the same two equations.

[Representation.lean](../Hstar/SystemF/Representation.lean) proves
`Converts.sound` for term and type beta conversion under arbitrary
contexts. If a source function takes each Church numeral to the numeral
for its specified result by these conversions, `Represents.compile`
supplies both a derivation and the same graph on Scott numerals.
This is a representation result about the compiled implementation.
The comparison with provably total functions of second-order arithmetic
uses Girard's external representation theorem in
[Proofs and Types, chapter 15](https://people.mpi-sws.org/~dreyer/tor/papers/girard.pdf#page=129).

## Untyped type families

[Family.lean](../Hstar/Pomagma/Family.lean) gives a second presentation of
the relational rules in the order completion. A type family takes a stack
of type arguments. A program paired with a family has a unary certificate
`Real` if it is pure and related to itself at every valid stack.
The separate predicate `IsType` requires a uniform meaning across different
representations of the same stack.

Each binary relation on pure behaviors has an atomic representation by its
table. The inductive decoder `Reads` interprets a universal type by testing
its body on the atomic representations. The theorem `Reads.unique` makes
the resulting relation unambiguous. Uniformity then permits substitution
of a compound family for the top variable, even when the family contains
quantifiers (`Rep.inst`). Composition with a stack push performs substitution.
The theorem `comp_all` lifts it through another binder.

The theorem `real_gen` checks freshness by shifting the context, and
`real_spec` specializes a quantified certificate. The theorem `packed_app`
uses the type and program projections of one argument certificate.
At the Church numeral type, `real_numeral` identifies an actual numeral.
At its endomorphism type, `real_numeric` proves numerical totality after
adaptation to Scott numerals. The theorems `real_range` and `real_total`
give bounds and equalities involving the enumeration of boxed Church
numerals. These are local soundness proofs. The source translation above
still targets the scoped calculus.

## Arithmetic with full comprehension

[Arithmetic.lean](../Hstar/Pomagma/Arithmetic.lean) reuses the stack
operations for a classical proof system. It interprets expressions as
triples of a natural number, a set of natural numbers and a proposition.
The predicate `Form` requires a uniform interpretation on every stack
representing the same environment. The predicate `Valid` requires truth
on every valid stack. The theorem `Reads.unique` makes decoding functional,
and `consistent` exhibits the invalid formula zero.

A number n is represented by the triple with number n, empty set and false
proposition. Write D(x) for the formula x = x + 0, which recognizes these
triples. Number quantifiers are relativized to D. Set quantifiers range
over all triples and read just the set field via membership. Set equality
is agreement on all numbers. A binder returns both the universal closure
of its body over all triples and the set of numbers satisfying its body.
The theorems `collect_in` and `collect_out` prove comprehension in both
directions for guarded inputs. There is no restriction on quantifiers in
the body. The theorem `induction` gives induction for any set, hence also
for the set collected from any formula.

[Stack.lean](../Hstar/Pomagma/Stack.lean) proves syntactic substitution
independently of that semantics. In any algebra satisfying `Stack.Laws`,
the theorem `Laws.specialize` identifies composition with a stack push
with capture-free substitution, including beneath arbitrarily many
binders. This separates the equational requirements of a proof translation
from semantic soundness. A formalization of the translation of whole
second-order arithmetic proofs is outside these modules.

## Review

```sh
lake build Hstar.SystemF.Representation Hstar.Pomagma.Family
lake env leanchecker Hstar.Pomagma.Family
lake build Hstar.Pomagma.Arithmetic Hstar.Pomagma.Stack
lake env leanchecker Hstar.Pomagma.Arithmetic
lake env leanchecker Hstar.Pomagma.Stack
for m in Certificate Totality Representation; do lake env leanchecker Hstar.SystemF.$m; done
lake env leanchecker --fresh Hstar.SystemF.Substitution
lake env leanchecker --fresh Hstar.SystemF.PairTypes
lake test
```

The theorem statements and their axiom lists are pinned in
[Test/Headlines.lean](../Test/Headlines.lean).
