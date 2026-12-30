# Finite indices for ranked proofs

The full and arithmetic proof translations work with finite program
indices and a small generated equality. Every equality between two
program indices has a finite, executable conversion certificate. A
proof in this calculus transports back to the [ranked calculus](ranked-calculus.md)
with the same rank and program. The proof rules still include induction
and explicit permission for comprehension.

All Lean names below are in
`Hstar.Observation.Completion.Reflection.Formal`.

## Where the equations live

Program conversion has no semantic premise. A raw `Term` consists of
the substitution combinator `S`, the constant combinator `K`, the join
combinator `J`, and application. [FiniteConversion](../Hstar/Oracle/FiniteConversion.lean)
defines `Converts` as the equivalence and application congruence generated
by the following equations. Write `I` for identity, `BOT` for the least
behavior, `∘` for composition, `[f,g]` for the pointwise pair of programs,
and `first` and `second` for its projections. Application associates to
the left.

```
I ∘ f = f                              f ∘ I = f
(f ∘ g) ∘ h = f ∘ (g ∘ h)
(S f g) ∘ h = S (f ∘ h) (g ∘ h)        (K f) ∘ g = K f
first ∘ [f,g] = f                      second ∘ [f,g] = g
S (K ∘ f) g = f
BOT f = BOT                            BOT ∘ f = BOT
```

The last two let the older basis interface carry an unused field at
bottom. The rules suffice for substitution and the two arithmetic folds.
`Converts.sound` verifies them in the completion. No completeness for
observational equality is claimed.

`Program` is the quotient of finite terms by this generated relation.
[Certificate.exact_conversion](../Hstar/Oracle/ConversionCheck.lean)
states that `code x = code y` if and only if some certificate passes
`Certificate.check` at those exact endpoints. A certificate tree records
the rule and parameters at each node. Transitivity checks literal equality
of its intermediate terms. The following examples check a valid chain
and reject one with an incorrect middle term.

```lean
import Hstar.Oracle.ConversionCheck
open Hstar Hstar.Observation.Completion.Reflection.Formal.Certificate
#eval (trans (left .s) (symm (right .s))).check
  (.comp .identity .s) (.comp .s .identity)
#eval (trans (left .s) (symm (right .k))).check
  (.comp .identity .s) (.comp .k .identity)
```

Existence of a certificate is a different question from checking a
supplied certificate. The quotient proof does not automatically print
a certificate. The checker covers program conversion, and Lean checks
the enclosing proof derivation. Lean reports propositional extensionality
and quotient soundness for `Certificate.exact_conversion`. It also
reports classical choice for `compile`, `arithmetic` and `interpret`.
The construction does not establish an executable proof exporter.

## What the proof compiler retains

A [Layout](../Hstar/Oracle/FormalQuery.lean) records equations between
programs, implications, conjunctions and the two binder flags. It is
proof metadata. Substitution recurses on this structure and lifts the
environment map at a binder. The substitution laws hold with just the
generated congruence. The metadata is erased in the final ranked program.

| Result | Guarantee |
| --- | --- |
| `compile`, `arithmetic` | Produce derivations with these indices directly from the corresponding source proofs. |
| `Layout.eval_pull` | Interpretation commutes with substitution at any layout. |
| [`exact_output`](../Hstar/Oracle/FormalAction.lean) | Interpretation of a translated formula is literally the previous `lower` result. |
| [`interpret`](../Hstar/Oracle/FormalProof.lean) | Transports arbitrary target derivations when the policy on collection certificates is preserved. |
| `realizeArithmetic`, `realizeFull` | Transport both translations, preserving table certificates in the arithmetic case. |
| [`eval_finite`](../Hstar/Oracle/FormalInstances.lean) | Every interpreted layout body has a finite term, including intermediate proof indices. |

The two policies differ in what they allow the compiler to collect into
a new zero-set name. In the full fragment every layout is eligible. In
the arithmetic fragment the compiler must supply a table construction.
Neither policy infers existence of a set from a rule for extracting a
witness to an already established existential statement.

## Why check the parameters

The algebraic translation is parametric in the seed, step and decoder.
Soundness uses two equations. The decoder sends the seed to `K` and its
composition with the step equals the right injection, which passes the
step argument to the second case handler. `tree_split` supplies finite
programs for the leaf seed, the step that forks with a fixed left child,
and the decoder. The leaf label and fixed child can be arbitrary finite
terms. `tree_consistent` shows there is no closed derivation of absurdity
for any such instance.

`constant_failure` checks the opposite boundary. Set the step to the
constant function returning the seed. Its composite with identity is
convertible to the constant seed. Reflexivity contradicts the rule
separating a step from the seed. Thus a formal proof cannot by itself
validate a proposed presentation. In a search implementation one option
is to enable the data rules only after obtaining the two decoder equations.

## Scope and review

This gives a syntactic interpretation of the repository's two source
calculi with a consistency check for a family of concrete presentations.
The target still has the Hilbert rules of `QueryCalculus`, a record of
the logical structure of each query, and a comprehension policy. Reducing
these to a smaller set of Horn rules over program order and ranked
judgments remains open. The tree example embeds the unary source
signature along a branch. The separate [projection algebra](projection-algebra.md)
and [membership induction](insertion-sets.md) apply directly to branching
data.

```sh
lake build Hstar.Oracle.ConversionCheck Hstar.Oracle.FormalInstances
lake env leanchecker Hstar.Oracle.FormalProof
lake test
```

See the [proposed reduction to rules on programs](reflection-roadmap.md)
for the remaining proof obligations and a comparison protocol.
