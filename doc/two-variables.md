# Full arithmetic with two variables per added rule

One unary relation, eleven clauses and the [background laws](background-laws.md)
suffice to translate proofs of [full second-order arithmetic](source-arithmetic.md).
Each clause uses at most two variables and at most two premises. Every
variable occurs in a premise. No rule requires a new binary relation or
a new function of positive arity. The clauses are ordinary implications
between positive facts on programs.

## The change

Read the two ends of an implication from the proof itself. Start with
[the eleven clauses](eleven-clauses.md). Write `Proof(z)` for the unary fact,
`p ⊢ q` for `Proof(p & q)`, `&` for pairing at a common input, `h,t`
for the two projections and `f[z]` for composition. Change only rows
four and seven, transitivity and conjunction introduction.

```text
Proof(z), t[z] ⊢ u    ⇒    h[z] ⊢ u
Proof(z), h[z] ⊢ u    ⇒    h[z] ⊢ t[z] & u
```

To recover both original rules use `z = p & q`. Then `h[z] = p` and
`t[z] = q`. In the other direction the interpretation of `Proof(z)`
already says that `z` pairs two propositions pointwise. Hence its
projections give an implication. This uses a property of proofs.
An arbitrary program need not pair its projections.

A second version uses `h[z] ⊢ t[z]` as the first premise of both rows.
Now the original rules apply directly. [FoldPair.exact](../Hstar/Oracle/FoldPairTransfer.lean)
proves equivalence of the two logical cores with this change even under
arbitrary additional rules, including rules deriving equations. The
version taking `Proof(z)` directly has the stronger requirement on
the interpretation of newly added facts.

## The complete candidate

For the local join version, here is the list with the direct premise,
ordered as in Lean. The [notation and expansions](eleven-clauses.md)
use `eq` for pointwise equality, `ok p` for `p ⊢ p`, `N` for negation,
`R` for rejection of all witnesses and `F` for false. The programs
`L,D` project the two values being compared, `keep` retains the
remaining environment, and `pack = h & t`. The ground sequent `E`
applies a common function to equal inputs. The generator is
`G x = x I K K J S` with identity `I`, constant formation `K`, join
`J` and substitution `S`.

```text
Proof(z), t[z] ⊢ u            ⇒ h[z] ⊢ u
Proof(z), h[z] ⊢ u            ⇒ h[z] ⊢ t[z] & u
ok p                          ⇒ eq(L,D) & N (N (p[keep D])) ⊢ p[keep L]
                              ⇒ Proof(E)
Proof(z), Proof(E[x])         ⇒ Proof(z[x G])
ok p, ok q                    ⇒ p & q ⊢ p
ok p, ok q                    ⇒ p & q ⊢ q
p[t] & q[pack] ⊢ F            ⇒ p ⊢ R q
ok q                          ⇒ (R q)[t] & q[pack] ⊢ F
A ⊢ A[b]                      ⇒ p ⊢ eq((Y b)[L], (Y b)[D])
ok q                          ⇒ request q ⊢ F
```

In the penultimate row `Y b` is the least fixed point of `b`.
Here `A` is local notation for a predicate depending on `p`.
The [invariant](../Hstar/Oracle/TripleClauses.lean) is the program
`A = R (p[h] & N (eq(t·L[h],t·D[h])))`, with `·` denoting pointwise
application. In particular `A` contains the variable `p`. In the last
row [request](../Hstar/Oracle/LocalJoinClauses.lean) rejects every
proposed name for the collection described by `q`. The output says
that such universal rejection leads to false. The alternative list
changes the request to [universal vanishing](../Hstar/Oracle/AnnihilatorClauses.lean)
and adds [one closed separation fact](../Hstar/Oracle/PolarClauses.lean).

## What Lean checks

The Boolean parameter is false for the direct premise and true for
the reconstructed one. Both versions work with either of two existence
principles. The [literal lists](../Hstar/Oracle/FoldPairRules.lean)
are combined with the principles in [FoldPairTransfer](../Hstar/Oracle/FoldPairTransfer.lean).
Names are relative to `Hstar.Observation.Completion.Reflection.FoldPair`.

| Principle | Unary clauses | Membership of a datum x in a set named p | Translation over a program algebra |
| --- | ---: | --- | --- |
| [Local joins](local-joins.md) | 11 | `x ≤ p` in observation order | `local_of_algebra` |
| [Annihilators](annihilators.md) and separation | 12 | `p x = BOT` for least program `BOT` | `vanish_of_algebra` |

* `shape` checks the bounds on the added clauses. The two-variable
  limit excludes background computation, such as `S f g x = f x (g x)`.
* [localJoin_arithmetic and vanish_arithmetic](../Hstar/Oracle/FoldPairModel.lean)
  translate every source proof into a finite ground deduction and check
  that every translated consequence is true at every assignment. These
  standalone versions include the two computation rules,
  [six equations](short-basis.md), ordinary congruence and
  [one equality export](mixed-equality.md). The resulting lists
  have twenty and twenty-one clauses respectively.
* [deletion](../Hstar/Oracle/FoldPairDeletion.lean) carries the
  [countermodel](separation-deletion.md) to both two-variable variants.
  Removing separation from the annihilator theory loses the translated
  assertion that the set of nonzero numbers exists.

## What needs measurement

The first version can start with a single stored theorem and look up
the projections. The three-variable version can start with an existing
decomposition of that theorem. Which way is cheaper depends on which
compositions and pairings are present. Having at most two variables
bounds the number of assignments of classes to a row by the square of
the class count. This gives no such bound on saturation time or on the
number of useful deductions. The second version provides a control
whose unbounded consequences are known to agree with the original.

```sh
lake build Hstar.Oracle.FoldPairModel Hstar.Oracle.FoldPairDeletion
lake env leanchecker Hstar.Oracle.FoldPairTransfer Hstar.Oracle.FoldPairModel Hstar.Oracle.FoldPairDeletion
```

## Try an impredicative instance

This example forms the intersection of all sets containing zero
and closed under successor. The new set is defined using a quantifier
over all sets, including itself. In the ordinary model the intersection
is the whole set of natural numbers. The example translates the
comprehension proof directly without simplifying that definition.

In the Lean code, `num` and `sets` are the two sorts. Lists of sorts
describe the variables in scope, innermost first. The variables `X`
and `Y` read the same set before and after binding the step variable
`m`. The parameter `false` selects the direct first premise. The two
targets use the Scott representation of numbers with order and
vanishing respectively for membership.

```lean
import Hstar.Oracle.FoldPairModel

open Hstar.Power Hstar.Power.Base Hstar.Power.Source
open Hstar.Observation.Completion.Reflection
open Loop.Ground (scott)

-- A number belongs to every set containing zero and closed under successor.
def belongs : Formula [num] :=
  let X : Object [sets, num] sets := .var .here
  let n : Object [sets, num] num := .var (.there .here)
  let m : Object [num, sets, num] num := .var .here
  let Y : Object [num, sets, num] sets := .var (.there .here)
  .all sets (.imp (.and (.mem .zero X) (.all num (.imp (.mem m Y) (.mem m.next Y))))
    (.mem n X))

def sentence := collect (Γ := []) belongs
def sourceProof : Proof [] sentence := (Axiom.comprehend belongs).close

example : Mixed.Derives (FoldPair.localJoin false)
    (.holds (Flat.Spell.target scott .j sentence.encode)) :=
  (FoldPair.localJoin_arithmetic false sentence).1 sourceProof

example : Mixed.Derives (FoldPair.vanish false)
    (.holds (Flat.Annihilator.Literal.target Delta.alphabet sentence.encode)) :=
  (FoldPair.vanish_arithmetic false sentence).1 sourceProof

#print axioms FoldPair.localJoin_arithmetic
#print axioms FoldPair.vanish_arithmetic
```

After the build above, save the block as `Impredicative.lean` and run
`lake env lean Impredicative.lean`. Both proofs use only propositional
extensionality, classical choice and quotient soundness. The translation
theorems produce proofs of finite derivability. Running the example
does not enumerate all the intermediate programs of a derivation.
