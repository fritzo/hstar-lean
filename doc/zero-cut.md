# Second-order arithmetic from a zero equation

One extra binder suffices to interpret the [full arithmetic calculus](power-arithmetic.md)
in the completed observation order. [CutCompiler](../Hstar/Oracle/CutCompiler.lean)
translates finite derivations. [CutArithmetic](../Hstar/Oracle/CutArithmetic.lean)
proves truth equivalence for every formula. The restriction to ordinary
application has a sharp obstruction. On the representation below, the
[paired binder](bounds-and-closures.md) alone accepts only conjunctions of
fixed membership requirements or the constantly false condition, when the
zero verdict must be independent of the representative.

## One binding operation

Write 0 for BOT in equations about observations, and write the Scott
numeral for zero as K. The join of a family is its least upper bound.
For a body b with free variable x, take

```text
Z x. b    =    ⋁ { x | b = 0 }.
```

The right side evaluates b at each completed x. The binder returns the
join of the inputs, so there is no separate output expression. Bodies
may contain further cuts. The join need not itself solve the equation.
[ZeroCut](../Hstar/Oracle/ZeroCut.lean) proves the exact upper-bound rule
`cut_le`. In particular Z x. b vanishes just when no nonzero x solves b.

[CutTerms](../Hstar/Oracle/CutTerms.lean) has four constructors — variable,
one of nine pure constants, application, and Z. Formulas denote values,
with truth expressed by vanishing. Write p | q for their join and use a
fresh u in the first line.

```text
¬p              Z u. p
p ∧ q           p | q
p → q           ¬(p | ¬q)
N x             Z h. h x
x ≤ y           (N y) x
∀ nonzero x. p  Z x. ¬p
n ∈ x           x n
```

Here N is the annihilator, the largest test vanishing at its argument.
The last line uses the Scott numeral for n. For number quantification
the body is guarded by the equations that the numerical cast fixes x
and the numerical test returns the identity. These equations characterize
the numerals even in the completion (`number_iff`).

Z is a formation rule on open expressions. A free parameter can occur
negatively. For example, Z u. p with unused u jumps from TOP to BOT as
p grows from BOT to any nonzero value. Abstracting the parameter as an
ordinary program would contradict monotonicity. In particular, the proof
does not give a new closed constant of pure untyped lambda-join calculus.

## Why comprehension is exact

Every completed x determines a predicate by reading its numerical zeros.
For any formula p(n) the following expression names that predicate.

```text
c(p) = Z x. ∀ numerical n. p(n) → x n = 0
```

The displayed equality to zero means the observation x n itself. Each
required zero survives the join since application preserves arbitrary
joins in its function position. If p fails at m, the singleton equality
test for m is an admissible candidate, and its value at m is the identity.
Thus c(p) m vanishes exactly when p(m) holds.

Even the everywhere-true predicate has a nonzero name. The function
λx. x BOT BOT vanishes on all numerals and succeeds on TOP. This is why
the unguarded quantifier over nonzero values suffices for sets. Arbitrary
parameters need no test for being well-formed classifiers. Equality of
sets remains extensional agreement on numerals, since different values
can represent the same set.

## Proof transfer

A target sequent p ⇒ q says that p = 0 entails q = 0. The target keeps
one bit per context slot to distinguish numerical inputs from arbitrary
nonzero inputs. Its terms carry no sort. [CutCalculus](../Hstar/Oracle/CutCalculus.lean)
proves `Seq.sound` independently of the source system. Two rules concern
a cut applied to an observation a. Write B for Z x. b(x).

```text
B a = 0, b(r) = 0  ⇒  r a = 0

q = 0, b(x) = 0  ⇒  x a = 0     (fresh nonzero x)
---------------------------------------------------
q = 0            ⇒  B a = 0
```

[CutDerivation](../Hstar/Oracle/CutDerivation.lean) derives both membership
directions and existential comprehension using these rules, numerical
equality tests and ordinary logic. There is no comprehension constructor
in the target proof type. The calculus also contains logical rules,
arithmetic equations, a numerical induction rule and checks on allowable
instantiations. It is a finite collection of rule schemas with binders.

`Power.lower_sub` checks substitution under the binders.
`Power.lowerProof` maps any proof in the full Hilbert presentation of
second-order arithmetic to a target derivation. `Power.lower_sentence`
reflects as well as preserves truth of closed sentences in the standard
model. These statements concern derivability and semantic truth separately.

[CutSize](../Hstar/Oracle/CutSize.lean) counts unshared syntax trees with
one node per variable, constant, application or cut. Membership adds one
node, universal set quantification adds two, numerical quantification adds
48 and naming adds 57. `Power.lower_nodes` proves a linear upper bound of
57 times the source size. This counts the arithmetic constants as atoms
and says nothing about the ranks of equivalence classes in an enumeration.

## What the paired binder can see

Write P(x) for the numerical zero set of x. An extensional zero verdict
has the form f (N x) x = 0 exactly when v(P(x)), for every completed x.
[PairedVerdicts](../Hstar/Oracle/PairedVerdicts.lean) proves `verdict_iff`.

```text
Such a completed f exists iff v is constantly false
or there is a fixed S with v(P) equivalent to S ⊆ P for all P.
```

The converse takes a join of the evaluations at the required rows.
For arbitrary S this is a completed value. A finite S gives an ordinary
finite join of applications. The proof of necessity has three steps.

[PairedLimits](../Hstar/Oracle/PairedLimits.lean) proves upward closure of
accepted zero sets by approximating a negative test from below. For a
larger zero set, start with its canonical name. On the rows to be removed,
add the annihilator of each finite stage of a chain approaching TOP.
These added values are nonzero at every stage, but have greatest lower
bound BOT. The corresponding failure tests increase to the required
test. Continuity transports the common zero verdict to the limit.

Acceptance is also closed under binary intersection. A program returning
BOT on both mixed corners (BOT, TOP) and (TOP, BOT) returns BOT at
(TOP, TOP) by strictness. Apply this to two independently gated tables
with the same negative observer. Decreasing countable intersections
then follow by directed continuity of growing tables. Since the rows
are countable, intersecting one accepted witness for each optional row
gives the least accepted set whenever any set is accepted.

The stronger hypothesis that the entire output is representative-independent
forces it to reverse inclusion. Consequently the unrestricted join D f
is just the result at the empty zero set (`paired_collapse`).

## Canonical pairs

Requiring one representative per predicate changes the available tests.
[CanonicalNames](../Hstar/Oracle/CanonicalNames.lean) proves that replacing
x by c(P(x)) is extensive, monotone and idempotent. This closure is
discontinuous. The canonical names of decreasing numerical tails all
vanish at the infinite successor chain, whereas the name of their empty
intersection is TOP. Their join therefore need not be canonical.

[CutPairs](../Hstar/Oracle/CutPairs.lean) defines an exact restricted
binder using Z. Its value on f is the join of f (N c(P)) c(P) over all
predicates P. It is bounded by D f, and it computes the negative name
of an intersection whenever the callback gives the corresponding negative
names (`Raw.pairs_inf`). On these pairs a single negative membership query
uses N c(P) applied to a singleton equality test (`canonical_dual`).
The unrestricted classification above does not apply to this narrower
interface. Even here, no completed callback produces a nonzero observation
exactly on the full set (`no_canonical_totality`). Nested cuts supply the
remaining operations in the proof translation.

## Verification

```sh
lake build Hstar.Oracle.CutCompiler Hstar.Oracle.CutPairs Hstar.Oracle.CutSize Hstar.Oracle.CanonicalNames Hstar.Oracle.PairedVerdicts
lake env leanchecker Hstar.Oracle.CutCompiler Hstar.Oracle.PairedVerdicts
lake test
```
