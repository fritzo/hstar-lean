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
