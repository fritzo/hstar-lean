# Sets as executable tables

Each set name is a program. A table entry is just two applications
and a test against the least program. Membership uses one of those
very same programs. The [seven conditions](../Hstar/Oracle/AppliedTheory.lean)
suffice for proof transfer from Zermelo–Fraenkel set theory with
choice (ZFC).

## Reading the programs

Write `BOT` for the least program and use juxtaposition for application.
A witness contains two programs, a recognizer `d` and an accepted
program `m`. A datum is any solution of `d x = [x]`, where `[x]`
is the evaluation program taking a test `f` to `f x`. The same data
serve as sets and as indices of binary tables.

| Mathematical reading | Program test |
| --- | --- |
| Table `i` relates `x` to `y` | `i x y = BOT` |
| `y` belongs to `x` | `m x y = BOT` |
| Two sets are equal | Their programs are equal |

The seven conditions require extensional membership, an inductive
set, constant singleton tables, pointwise joint denial of tables,
comparison for a common output, [selection and mixing](selection.md).
The old requirement that the stock contain the membership table
follows by using `m` itself. Nothing requires every program on the
ambient domain to belong to the stock.

[Applying.translate](../Hstar/Oracle/AppliedTheory.lean) gives a
Horn derivation of the shared translation from each source derivation.
The translated sentence asserts existence and validity on all such
witnesses. [Applying.collapse](../Hstar/Oracle/AppliedTheory.lean)
shows that opposing source proofs would equate any two programs.
[Applying.zfc](../Hstar/Oracle/AppliedModel.lean) checks consequences
against the intended domain of sets. The lower bound uses the
formalized source calculus. There is no claim of an upper bound.

## How can a point implement its own table?

A special argument can read a tag without disturbing the answers on
data. [Callable.realize](../Hstar/Oracle/CallableData.lean) starts
with any enumerable family of tags with a program testing equality.
It builds new points `p i` so that `p i (p x) (p y)` is **any** prescribed
completed value for each triple of tags. No restriction is imposed on
duplicate tables.

Use a pair with first and second projections. Let `yes` and `no` be
the two Boolean selectors returning their first and second arguments.
A probe `u` always returns the pair `(yes, BOT)`. Define

```
tag x    = second (x u)
flag x   = first (x u)
p i x    = flag x (no, i) (f i (tag x))
```

Then `p i u = (no, i)`, so `tag (p i) = i` and `flag (p i) = no`.
It follows that `p i (p x) = f i x`. The payload `f i x` reads the
tag of its next argument and returns the prescribed value. This
construction never calls itself. It reduces the tabulation problem
to the [usual construction on discrete data](../Hstar/Oracle/CallbackModel.lean).
The payloads can require infinite joins. We have proved existence in
the completion, with no claim that all the points are finite terms.

The table operations available **in** the stock remain important.
Closing it under arbitrary program formation, including the stock's
own universal evaluator, would invite a diagonal contradiction.

## A boundary proved inside the calculus

[Applying.omitted](../Hstar/Oracle/AppliedDiagonal.lean) excludes the
binary table taking `x,y` to the truth of `x x y = BOT`. If it were in
the stock, its complement would have some name `i`. Evaluating on
`i,i` would make `i i i = BOT` equivalent to its own negation.
[Applying.proof](../Hstar/Oracle/AppliedDiagonal.lean) turns this
observation into a Horn derivation. The self-application combinator
`S I I`, where `S` is substitution and `I` is identity, is outside
the data of every witness. There is no conflict with unrestricted
application of programs in the ambient algebra.

## One theory for sets and recursive programs

[Applying.Recursion.theory](../Hstar/Oracle/AppliedAcceleration.lean)
combines the seven laws, [the program background](conservative-stages.md)
and a shorter form of [membership stages](stage-induction.md).
The three theorems `sound`, `zfc` and `conservative` in that namespace
give intended soundness, the source proof transfer and elimination of
34 native signed shortcuts, respectively.

For each recursion and observer we require a set whose members are
exactly the stages where the observation changes. An observation
changing at the limit must change somewhere. At a changing stage
there is a member at which one more recursive step changes the
observation. A minimal member of the set of changes now suffices
for induction. [The model](../Hstar/Oracle/AppliedStageModel.lean)
makes all stages outside the supporting inductive set constantly
`BOT`, so the statement needs no parameter for that support. The
stage program is still shared by every recursion and observer.

The shared staged assertion has 509 distinct application subterms,
including the whole set theory. This excludes the background laws.

[Adding nested universes](set-universes.md) strengthens the set
theory while retaining the same stage program and shortcut elimination.
