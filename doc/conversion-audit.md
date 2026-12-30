# Eighteen conversions from computation and fresh probes

All eighteen [conversion schemes](finite-sequents.md#equation-budget)
on the tree presentation have finite equality proofs from substitution,
constants, absorption by the two bounds and one fresh-variable rule.
The theorem [`Audit.eliminate`](../Hstar/Oracle/AuditSpine.lean)
uses the actual finite terms. Lean names here are relative to
`Hstar.Observation.Completion.Reflection`.
The [ground conversion audit](guarded-conversion.md) removes fresh
probes from closed equality proofs and treats the guarded presentation.

## Proof system

[`Audit.Equal`](../Hstar/Oracle/AuditFresh.lean) is a congruence on
finite open applicative expressions. Closed program constants may
be expanded at applications. The substitution combinator `S`, constant
combinator `K`, least behavior `BOT` and greatest behavior `TOP` obey

```
S f g x = f x (g x)
K x y = x
BOT x = BOT
TOP x = TOP
```

If the variable `i` is fresh for both `f` and `g`, a proof of
`f i = g i` gives a proof of `f = g`. Each expression carries a
computable upper bound on its variable indices. The single premise
uses the same variable on both sides. Soundness follows by changing its
assignment. The proof uses no laws for join apart from the assumptions
on the two closed bounds, which have their usual finite spellings.

## Audit by groups

The [calculation](../Hstar/Oracle/AuditEquations.lean) works in every
extensional combinatory algebra satisfying the specified hypotheses.
Write `I` for identity, `B f g x = f (g x)` for composition and
`pair a b f = f a b` for pairing.

| Schemes | Count | Additional ingredients beyond substitution and constants |
| --- | ---: | --- |
| Left and right identity, associativity, distribution, constant composition | 5 | Extensionality |
| First and second projections, dropping a pointwise argument | 3 | Extensionality |
| Least application and composition | 2 | Least absorption, extensionality for composition |
| Substitution and application under a binder | 2 | Extensionality |
| Two tag cases, cancellation, predecessor step | 4 | Decoder laws, greatest absorption for the second tag, extensionality |
| Two fold equations | 2 | Decoder laws and extensionality |

For example, applying `S (B K f) g` to a fresh `x` gives
`K (f x) (g x) = f x`. Dropping the probe proves the equation.
The binder operation `unc f e x = f (pair x e)` needs two probes
for substitution under it. [AuditPrograms](../Hstar/Oracle/AuditPrograms.lean)
also checks the compiled six-argument fold body and derives the
fixed point unfolding by substitution and constants. Leastness is
unnecessary for these equations.

For a general alphabet the decoder must return the first selector on
the seed and the second injection with the original payload after one
constructor. The two laws themselves follow by computation for every
tree spine, whatever the leaf payload and fixed side tree.

## Why these are finite derivations

Take the quotient of open expressions by `Audit.Equal`. It satisfies
extensionality because every two representatives admit a common fresh
probe. Instantiate the algebraic calculation in that quotient and read
equality back as derivability. With those closed equalities allowed
as background, `Audit.exact_iff` proves equivalence in both directions
and `Audit.consistent` checks consistency of the 32-clause calculus.

This is a relative proof about equational conversion. An engine working
only with closed terms still needs a way to carry out fresh probes,
or can keep the eighteen proved schemes as shortcuts. There is no claim
that a given saturation implementation already derives all of them.
The model checks for the reflection rules and induction use stronger
semantic facts separately.

```sh
lake build Hstar.Oracle.AuditSpine
lake env leanchecker Hstar.Oracle.AuditSpine
lake test
```
