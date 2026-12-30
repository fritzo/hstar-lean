# Hereditarily finite sets as programs

Two presentations give exactly the same enumerator of hereditarily
finite sets. Start with binary insertion trees and identify equal sets.
Or start at the empty set, iterate the power set program, and enumerate
the members of all the stages. The equality holds on **every completed
callback**. The program for power set uses the tree enumerator internally.

The construction also supplies two useful views of each individual set.
Its canonical value admits an equality test. Its member enumerator
turns inclusion into ordinary program order. Moving from the first to
the second is a finite program. In the other direction there is a
monotonicity obstruction.

All results concern the [completion](completed-observations.md).
Names below are relative to `Hstar.Observation.Completion`, mostly in
the namespace `Insertion`. We write `f x` for application, `f ∘ g` for
composition, `⊔` for join, `≤` for observational order, `I` for identity
and `BOT` for the least program. The program `C` exchanges arguments,
so `C f x y = f y x`. The box of `x` applies its callback to `x`,
meaning `box x p = p x`.

## Quotients without choosing representatives

Represent an object by the program enumerating its entire equivalence
class. Suppose `A` is a [presented datatype](data-projections.md)
with callback enumerator `d`, equality test `t` and a surjection `q`
to the desired objects. Suppose also that `e i j` returns `I` when
`q i = q j` and `BOT` otherwise. The letters `i,j` in program equations
stand for the programs representing the input data.

```text
collapse i p = d (fun j => e i j (p j))
overlap X Y  = X (fun i => Y (t i))
```

The first expression is a transposed [graph scan](unique-fixed-points.md).
It depends only on `q i` since it joins exactly the results `p j`
for that fiber. For equality, two fibers overlap exactly when they
are the same nonempty fiber. The expression for `overlap` uses only
ordinary equality on the original data. Enumerating all the new
objects just composes the callback with `collapse` before feeding it
to `d`. Repetitions disappear under join.

[QuotientPrograms](../Hstar/Oracle/QuotientPrograms.lean) proves
`DataPrograms.Identifies.equal` and builds the full datatype
`Identifies.quotient`. [QuotientTerms](../Hstar/Oracle/QuotientTerms.lean)
supplies the closed expressions given finite input programs.
The arbitrary surjection lives in the proof. Only the tests and
enumerator occur in the implementation.

## Positive tests for actual sets

The earlier [insertion model](insertion-sets.md) interprets a leaf as
empty and a fork `add x y` as inserting the set represented by `x`
into the set represented by `y`. Its equality is bisimilarity of the
membership graphs. Two finite programs quantify over immediate
members. For any callback `p` they satisfy

```text
scan  p (empty i) = BOT
scan  p (add x y) = p x ⊔ scan p y
every p (empty i) = I
every p (add x y) = p x (every p y).
```

When the callback returns only `I` and `BOT` on members, join computes
disjunction and application computes conjunction. No claim about
arbitrary truth values is needed. See
[MemberQuantifiers](../Hstar/Oracle/MemberQuantifiers.lean).

For a trial comparison `r`, define two operations.

```text
subset r x y = every (fun u => scan (r u) y) x
compareStep r x y = (subset r x y) (subset (C r) y x).
```

Take the least fixed point `equal` of `compareStep`. The transposition
makes every recursive call use a member of `x` as its first argument.
[InsertionEquality](../Hstar/Oracle/InsertionEquality.lean) proves
that on trees this returns `I` exactly for equal sets and `BOT`
otherwise. In [InsertionUnique](../Hstar/Oracle/InsertionUnique.lean)
`compare_unique` proves that any program obeying this recursion on
first arguments from the tree datatype agrees there with `equal`,
even as a function on **arbitrary second arguments**.

Now use `equal` as the test `e` of the quotient construction.
[InsertionPrograms](../Hstar/Oracle/InsertionPrograms.lean) constructs
the datatype `sets A` and the map `present A`. Its output is an
actual completed program. Equality of those programs is exactly
equality of the represented sets. The two simple insertion laws
`present_add` and `present_idem` remove a permutation and a duplicate.

## Two orders on the same sets

The canonical values are pairwise incomparable. Write `point x` for
the canonical value of a set `x`, and `members x` for its mathematical
extension. Fix the label datatype and suppress that parameter.
The finite program `out` acts by

```text
elements x p = out (point x) p = point x (scan (p ∘ present)).
```

It applies `p` to each canonical member and joins the results. The
following laws hold for all hereditarily finite sets.

| Program law | Set meaning |
| --- | --- |
| `point x ≤ point y` | `x = y` |
| `elements x ≤ elements y` | `members x ⊆ members y` |
| `elements z = box (point x) ⊔ elements y` | `z` inserts `x` into `y` |
| `elements y = elements x ∘ C out` | `y` is the union of `x` |

[SetElements](../Hstar/Oracle/SetElements.lean) proves the inclusion,
insertion and union laws. [SetPower](../Hstar/Oracle/SetPower.lean)
proves incomparability and `no_inverse`. With a leaf label available,
the empty set and its singleton already rule out any completed program
inverting `out` on all the canonical values. Such a program would
have to preserve a strict inclusion between distinct objects.

[SetRecursion](../Hstar/Oracle/SetRecursion.lean) computes the member
test and proves that graph recursion along membership is unique for
every [guarded body](unique-fixed-points.md). The theorem
`universe_seeded` needs only the unary fact `DataEnum d` about the
label enumerator. The program `member` is independent of the labels.

## Computing power sets twice

The output representation changes what the algorithm must check.
The first program, `subsets`, filters the universe by inclusion. It
takes `point x` to the member enumerator of the power set. The second,
`powerObject`, returns the canonical value itself and admits iteration.

To construct the canonical value, enumerate all candidate trees.
Check that every child of the candidate is a subset of the input.
For the reverse inclusion, test every subset of the input for
membership in the candidate. The extra fold `parts` uses the equations

```text
parts p (empty i) = p (empty i)
parts p (add x y) = parts (fun z => p z (p (add x z))) y.
```

For a positive test on the represented sets, these branches check
each subset without and with the inserted element. Duplicate branches
are harmless. [SetSubsets](../Hstar/Oracle/SetSubsets.lean) proves
`parts_signal`. [SetPowerObject](../Hstar/Oracle/SetPowerObject.lean)
proves `powerObject_at` and the finite denotation theorem `value_power`.
The construction never tries to invert `out`.

## A closed equation for the whole universe

The power set stages cover every hereditarily finite set.
Choose any leaf label, write `z` for the canonical empty set,
`P` for `powerObject` and `E` for the enumerator of `sets A`.
Let `shift f p = p ∘ f` and let `V g p` denote the least program
above `p` closed under `g`. Then
[SetStages](../Hstar/Oracle/SetStages.lean) proves

```text
orbit z P = box z ∘ V (shift P)
E = orbit z P ∘ C out.
```

The stages grow strictly in member inclusion. Coverage is by induction
on insertion trees. A stage containing both the inserted object and
the old set contains all the new members, so the next stage contains
the new set. The equation follows by comparing all callback results
in both directions. This is finite power set iteration through all
natural stages. Every individual object is finite. The enumeration
itself is an external program and does not establish an infinite set
inside this model.

## Arithmetic from the stages

The power set stages themselves are a presented infinite datatype.
The program construction needs no separate spelling of the stage
numbers. [StageData](../Hstar/Oracle/StageData.lean) uses the empty
set for zero, power set for successor, the orbit for enumeration and
the existing set equality test. Inclusion of stages is the usual
nonstrict order on their indices. Membership is strict order. In
particular `stage_body` licenses recursion using **all** earlier
stages. The natural numbers index the correctness proof in Lean.

There is an exact boundary to reusing the older arithmetic interface.
Let `z` be the seed, `s` the successor, `K a b = a` and
`R a b c = c a`. [StageDecoder](../Hstar/Oracle/StageDecoder.lean)
constructs a finite decoder `k`. It checks for the seed and enumerates
all possible predecessors, testing their successors for equality.
It satisfies `k z = K` and `k (s x) = R x` for every generated `x`.

[Splits](../Hstar/Oracle/ScottCases.lean) requires the second law on
**all completed inputs**. This power set program fixes `TOP`, the
greatest program, because it applies its input to a callback.
The global law would imply `K = k z ≤ k TOP = R TOP`. Applying both
sides first to `TOP` and then to `BOT` would give `TOP ≤ BOT`.
The obstruction applies to every successor fixing `TOP`, regardless
of the choice of decoder.

The ordinary fold already works under the weaker premise.
[StageArithmetic](../Hstar/Oracle/StageArithmetic.lean) proves
`iterateData_at` for any presentation indexed by natural numbers
whose successor advances the index. The initial value may depend on
an arbitrary parameter. Each iteration applies the action to the
previous result and that same parameter. In `stage_arithmetic`, adding
two stages iterates successor from the first stage. Multiplying them
iterates addition from the empty set. `value_arithmetic` checks both
finite terms. Generalizing the full proof translation to this local
decoder hypothesis remains open.

## Review

With finite programs for the labels and a finite name for one label,
`Insertion.value_stages` supplies explicit syntax for the second
enumeration. A singleton label type suffices. Use `DataTerms.one`
on any closed term.

```sh
lake build Hstar.Oracle.InsertionUnique Hstar.Oracle.StageArithmetic
lake env leanchecker Hstar.Oracle.SetStages Hstar.Oracle.StageArithmetic
lake test
```
