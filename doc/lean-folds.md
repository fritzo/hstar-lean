# From Lean folds to combinators

Lean functions that respect maps of constructor algebras have a faithful
translation at each [finite signature](church-representation.md). The
translation evaluates a Lean function at the algebra of trees, erases
the typing indices and compiles the resulting tree. It does not need
the syntax of the Lean function. The price is a naturality proof.
This is a value translation for a class of functions on small types.

## Which Lean functions

A signature `sig` with `n` positions specifies an arity for each
constructor. On a Lean carrier `A : Type`, a constructor of arity
`k` is a curried function accepting `k` elements of `A` and returning
one. A nullary constructor is an element. Write `Algebra sig A`
for a family of such operations and consider actual Lean values of type

```lean
(A : Type) → Algebra sig A → A
```

A value is **natural** if applying any map preserving all operations to
its output equals running it directly on the destination algebra.
The free algebra is built in Lean using `Part sig k`, where `k` counts
the missing arguments and `Data sig` means zero missing arguments.
The operation `tree` evaluates at this free algebra, and `denote`
interprets a tree by folding. Natural values are exactly the fixed
points of `denote ∘ tree`. Each tree corresponds to exactly one such
function. See `Folds.criterion`, `Folds.ext` and `Folds.representation`
in [ChurchNaturality](../Hstar/Oracle/ChurchNaturality.lean).

## What goes through

The projected program computes the original value when given arbitrary
constructor programs in any combinatory algebra. The constructor
programs are curried into Lean functions by application. The argument
for the carrier code can be anything. See `Native.act` and
`Native.bare_at` in [ChurchAction](../Hstar/Oracle/ChurchAction.lean).
`program` retains this argument, while `bare` supplies identity there.

For two natural values, native program order holds exactly when the
Lean functions are equal. `Native.equivalent` identifies equality with
provability in every certified bundle, even the empty one. Evaluation
has already compiled equal functions to identical syntax, so the
forward proof is reflexivity. Inequality gives both negative order
facts by the [four application rules](church-decision.md).
See `Native.rejected` in [ChurchLean](../Hstar/Oracle/ChurchLean.lean).

## A compositional test

Substitution gives a less trivial export. Add one distinguished nullary
constructor as an input slot. It can be used any number of times.
`fill z f` supplies the output of fold `f` in that slot of fold `z`
at each carrier and algebra. For `n` ordinary constructor arguments
define the finite program `T n` by

```text
T 0     = I
T (n+1) = S ∘ B (T n) ∘ C
```

Here `I` is identity, `B` composes, `C` exchanges arguments and
`S` applies two functions to a shared argument before applying the
first result to the second. With `a` a list of `n` arguments,
`T n z x a = z (x a) a`. Consequently any Lean equality
`fill z f = g` with natural `z` and `f` gives an ordinary program
equation provable by `Work.Direct.equations` alone.

```text
T n (bare z) (bare f) = bare g
```

The left side compiles the pieces separately. The derivation uses
extensionality on the shared arguments. See `Native.compile_eq` in
[ChurchSubstitution](../Hstar/Oracle/ChurchSubstitution.lean).
The Lean functions live under `Hstar.DependentSyntax.Church.Folds`.
Program results live under
`Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native`.

## Operations are programs

The translation preserves the identity and composition of natural
operations. An operation `z` is a fold with an extra nullary symbol
for a variable. Its program is `operator z = T n (bare z)`. If `w`
is another such operation and `compose` substitutes it for the variable,
the following equations hold on all programs and are provable with
the background equations.

```text
operator (hole sig)    = I
operator (compose z w) = operator z ∘ operator w
```

There is a program recovering the original fold. Write `F n` for
the function taking a value to the constant function of `n` arguments
with that value. Then `T n f ∘ F n = f` for **every** program `f`.
Thus `T n` is a split injection. Precomposing an operator with
`F n` and restoring the ignored carrier argument recovers the
translation of its fold. See `Native.retract` and `Native.restore`.

Different natural operations are incomparable in information order.
The negative proof uses the first distinguishing argument of the
underlying open fold. Turn that argument into a constant function of
`n` arguments and use application monotonicity. See
`Native.reject_operator` and `Native.operator_order`. This also covers
signatures with no closed trees, since the hole itself supplies a value.

## A necessary restriction

Equality testing yields a collision. With three nullary constructors,
compare the first two values, returning the first if equal and the
third otherwise. At the free algebra this always selects the third.
On Boolean inputs false, false, true it selects false. This Lean
function uses classical decidability of equality and violates
naturality. The two distinct functions compile to literally the same
program. See `Native.Collision.failure` and `Native.Collision.collision`.
Thus the type of a polymorphic Lean value alone is insufficient.

```sh
lake build Hstar.Oracle.ChurchCollision Hstar.Oracle.ChurchOperatorOrder
lake env leanchecker Hstar.Oracle.ChurchOperatorOrder Hstar.Oracle.ChurchRetract
```
