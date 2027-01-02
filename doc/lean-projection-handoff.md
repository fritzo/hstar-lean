# Linked projection and binary rules

The linked theory has 33 checked clauses. Its binary presentation adds two
names, `MACHINE` and `LEVELS`, and no relations to the five-tag
vocabulary. The [printer](../scripts/projection_rules.lean) isolates
17 additional rows and one explicit congruence shortcut. Its two versions
differ only in how they express general state change. Transposition
now follows by congruence. See the [named costs](#named-program-costs)
for the program and equality-tag experiments.

## Checked interface

[Handoff](../Hstar/Projection/Handoff.lean) uses the linked assertion
`Representation.levels` throughout. This assertion combines eight callable
universes, recursion, numerical representation and the list link.
With the trace machine named, the shared compact arithmetic changes
the packed sequent from 1,874 to 1,889 distinct applications. The
formula named by `LEVELS` alone has 1,882. The remaining
seven applications package the sequent with its truth antecedent.
The earlier 656-application premise has no computational links.
The [higher-order logic layer](hol-projection.md) shares both links
and omits the universe and recursion-stage assumptions.

The exported definitions contain only `MACHINE`. The printed theory
treats `LEVELS` as an abstract nullary subject to validity and four
bounds. Lean interprets that name by the full linked formula to prove
soundness. Recovering its internal structure in a search requires an
additional connection to that formula. The five printed assertions
alone do not expose the links.

* `Handoff.exact_rules` identifies the clause families with
  `Representation.bundle`. For every assignment into
  `Hstar.Observation.Completion`, the completed order of observable
  program behaviors, `Handoff.equivalent` compares the original reading
  with the binary one and `Handoff.sound` checks all 33 clauses.
  This equivalence keeps the original formula domain. For an arbitrary
  packed program, `Handoff.unpack` also requires reconstruction from
  its two projections.
* `Z2FORM` recognizes extended formulas, `Z2SEQ` is entailment and
  `Z2VALID` is validity under every environment. The five tags encode
  equality, conjunction, denial, equality to bottom and negation.
  `Handoff.zero` and `Handoff.shortNeg` give mutual entailment for the
  last two abbreviations, `COMP INR f` and `COMP INL p`, where `f` is
  a program and `p` a formula. `INR` and `INL` are right and left
  injections. Mutual entailment allows substitution in sequents and
  validity. It does not assert program equality.
* In the bounded Calculus of Inductive Constructions (CIC),
  [`CIC.Maps.checked`](../Hstar/Projection/MapProof.lean) proves that
  mapping twice equals mapping the composition. List recursion computes
  the empty and constructor cases. The two functions are endomorphisms
  of one arbitrary small type. `Maps.universal` transfers the membership
  statement to `Unified.bundle`. `Maps.derivation` supplies the premise
  of `Maps.mapMap`, so `Maps.replay` yields both validity and guarded
  native equality in the linked theory for any two program terms.
  See the [source calculus](lean-projection-calculus.md) for scope.

## Rule inventory

The numbered report includes the basis to make the additions auditable.
It spells the logical predicates `LFORM`, `LSEQ` and `LVALID` as
`Z2FORM`, `Z2SEQ` and `Z2VALID`. A comma separates premises, and
`|-` precedes the conclusion. Uppercase words are symbols and lowercase
letters are variables.
The first 33 positions follow the linked clauses. Positions 34–50 add
tag conversions, order bounds and reflection. These are presentation
choices for the same semantics. The text printer is outside the Lean proof.

| Status | Rows | Meaning |
| --- | --- | --- |
| Basis | 1–6, 8–9 | Closed combinator laws and computation |
| Shared | 10–11, 14–16, 23–28, 32–37 | Existing sequents, validity, native bridges and conversions, up to variable names and expansion of the pair and equality keys |
| Derived | 7, 12, 17–21 | Reflection through validity, substitution after double negation, and binary forms of the packed denial, fixed point, collection and separation laws |
| Shortcut | 13 | Application congruence, included explicitly in both exports |
| Delta | 22 | `Z2VALID LEVELS` |
| Delta | 29–31 | General state change, self-transition and output change |
| Delta | 38–41 | Both bounds for `LEVELS` at zero and one argument |
| Delta | 42–47, 49–50 | Both bounds for `MACHINE` through three arguments |
| Delta | 48 | Order reflection in the transition argument of `MACHINE` |

`APP` denotes application, `COMP` composition, `JOIN` binary join.
For programs `f`, `g`, `x`, the values of `SUBS f g` and `TRAN f g`
at `x` are respectively `f x (g x)` and `f x g`. `EQUAL`, `LESS` and
`NLESS` mean equality, observational order and its failure. `BOT` and
`TOP` are the least and greatest elements.

The logical keys are projections (`ZHD`, `ZTL`, and their nested forms
`ZLEFT`, `ZRIGHT`), uncurrying (`ZUNC`), pointwise pairing (`ZPUSH`),
equality (`ZEQ`), denial (`ZDENY`), negation (`ZNEG`), implication
(`ZIMP`), universal quantification (`ZALL`), truth and falsity
(`ZTRUE`, `ZFALSE`), collection (`ZREQUEST`) and fixed point premise and
conclusion (`ZPRE`, `ZPOST`). `Handoff.transport`, `congruence`, `fixed`
and `request` check rows 12, 13, 19 and 20 on the extended domain.

`Handoff.named`, `bounds` and `applied` check the linked premise.
[Machine separation](../Hstar/Projection/Certificates.lean) holds before
and after transition, output and state. `Handoff.endpoints` uses the
greatest state for the upper bound and the least for the lower bound.
Monotonicity covers all intermediate states. A fourth argument selects
from the resulting pair and can reach an extreme. The only conditional
three-variable rows are 10 and 11 (two positive sequents) and 14
(substitution guarded by both target formulas). Every added row uses at most two
variables, including the unconditional output equation.

## Trace alternatives

A single unconditional equation now handles both output relabeling and
argument transposition. The two exports differ only at row 29.
[`Handoff.migrate`](../Hstar/Projection/Handoff.lean) transfers every
proof from the local version to the closed one, including signed
inferences. This one-way result gives no bound on finite search time.

| Row | Local version | Closed version | Local tokens / characters | Closed tokens / characters |
| --- | --- | --- | ---: | ---: |
| 29 | State change with paired transitions | `Unified.state` | 35 / 133 | 69 / 291 |
| 30 | Self-transition | Same rule | 27 / 101 | 27 / 101 |
| 31 | Curried output equation | Same equation | 27 / 110 | 27 / 110 |

Counts omit the row number and status and count the inference marker
as one token. The remaining certificate uses 49 distinct applications
with the machine named. It removes the explicit pair of transitions
from the rule, though logical substitution may still construct tuples.

**Argument transposition.** In [Induction](../Hstar/Projection/Induction.lean)
write `B f g` for composition, `C f x y = f y x`, `I` for identity,
and `CI = C I` for evaluation with the argument first. Write
`o = C (MACHINE d) z` for observation from seed `z` under transition
`d`, and `R h = MACHINE (C ZTL) (COMP h ZHD)` for output relabeling by
`h`. Row 31 is `output_eq`, the equality of the functions sending `h`
to `o ∘ (B h)` and `R h ∘ o`. Specializing to `CI x` and evaluating at
an output program `f` gives

```text
o ∘ (C f) = TRAN (COMP R CI) (APP o f).
```

`transpose_eq` proves this identity over arbitrary completed programs.
`evaluateStep` derives it in the finite calculus from row 31 and open
conversions. `transposeStep` then uses congruence on `APP o f`.
The old conditional transposition rule and its closed certificate
are both gone. Row 30 now contains the independent self-transition rule.

**Transition changes.** When the two transition terms are identical,
`transportStep` uses `selfStep` directly. In the local proof of addition
commutativity this covers both uses in `addZero`. The two successor
proofs in `addSucc` and the two outer steps in `addComm` change the
result transition. They share two pair roots. Counting each certified
open conversion once gives the following high-level replay costs.

| Proof | Steps | Conditional equations | Pair roots | Extra applications for pairs |
| --- | ---: | ---: | ---: | ---: |
| List composition | 103 | 2 | 1 | 4 |
| Vector composition | 87 | 2 | 1 | 2 |
| Addition by zero | 11 | 2 | 0 | 0 |
| Addition commutativity, earlier | 371 | 7 | 5 | 19 |
| Addition commutativity, current | 301 | 6 | 2 | 11 |

**Fixed-point test.** Let `d` and `e` be transitions, `r` a state map
with `r (d a x) = e a (r x)` for every action `a` and state `x`, and
`f` an output program. Write `node d g` for the recursive step that
records output `g` and continues under `d`. For each `f`, set
`F = node d (f ∘ r)` and `t = MACHINE e f ∘ r`.
[`Unified.StateChange.fixed`](../Hstar/Projection/Certificates.lean)
proves `F t = t`. The two-variable least-fixed-point rule then gives
`Y F ≤ t` by `lower`. Here `Y` takes the least fixed point.
The two-variable uniqueness rule would give the reverse inequality.
`via_unique` checks the resulting transport with the explicit hypothesis
`∀ f, UniqueFix (node d (f ∘ r))`.

The missing step in that route is a uniqueness proof for the trace node.
`tails` shows that for every finite number of iterations, starting from
`BOT` and `TOP` still gives distinct results at every seed. Following
the tail recovers the distinction one step at a time. Thus even repeated
squaring cannot turn the step into a constant function to which the
constant uniqueness rule applies. This leaves other uniqueness arguments
open. The closed state certificate needs no such hypothesis.

## Program costs

The Scott fold now uses `Y (PAIR z ∘ h)`, where `Y` takes a least fixed
point, `PAIR` constructs a pair, `z` is the base case, `h` the step and
`∘` composition. General lists keep Scott constructors. Fixed vectors use
pairs ending in `BOT`. [`Streams.encode_vec_get`](../Hstar/Projection/Streams.lean)
identifies in-bounds lookup with application to the index.
`Streams.position_result` uses two maps, and `Streams.vector_result`
specializes the output map to the identity.

Each row counts distinct applications with existing names, with
`MACHINE` also named, and after full expansion to substitution, constant
formation and join (SKJ). Bit costs use a probabilistic context-free
grammar (PCFG) with the existing program vocabulary and the machine
expanded. Each occurrence costs the negative base-two logarithm of its
weight normalized across nullary and binary productions. Costs charge
trees, whereas application counts share equal subterms. The simplification
sample contained 16,627 equivalence classes. Compare rows within this
sample, separately from earlier measurements on larger samples.

| Program or projected statement | Existing | With machine | Expanded | Bits | Simplified bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scott map, previous fold | 14 | 14 | 72 | 83.04 | 82.86 |
| Scott map | 12 | 12 | 70 | 67.54 | 67.54 |
| Vector map | 8 | 8 | 67 | 50.27 | 50.27 |
| Addition program | 6 | 6 | 64 | 39.65 | 39.65 |
| Multiplication, previous | 13 | 13 | 70 | 82.84 | 82.84 |
| Multiplication | 14 | 14 | 72 | 75.21 | 75.21 |
| List composition, previous fold | 56 | 42 | 115 | 499.57 | 492.12 |
| List composition | 52 | 38 | 111 | 453.06 | 446.16 |
| Vector composition | 48 | 34 | 110 | 385.02 | 378.12 |
| Lookup after map, Scott control | 52 | 38 | 113 | 428.91 | 411.41 |
| Lookup after map, vector | 48 | 34 | 109 | 384.27 | 359.61 |
| Addition commutativity, previous fold | 38 | 24 | 96 | 555.41 | 541.24 |
| Addition commutativity | 36 | 22 | 94 | 524.40 | 510.60 |
| Irrationality, previous fold | 75 | 61 | 132 | 954.56 | 931.09 |
| Irrationality, previous arithmetic | 69 | 55 | 126 | 846.03 | 823.68 |
| Irrationality of the square root of two | 62 | 49 | 120 | 754.58 | 739.72 |
| Mordell equation, statement only | 74 | 62 | 132 | 896.22 | 866.75 |

Map parameters are the left and right injections. Lookup uses the left
injection and identity output. The additional universal decidable
arithmetic statement (class $\Pi^0_1$) is $m^2+2\ne(n+4)^3$ for natural
numbers $m,n$. The offset excludes the small solution with cube base 3.
The script also prints controls with casts at intermediate operations.

## Named program costs

Naming `MACHINE` saves approximately 70 bits per occurrence on this
simplified sample. Its weight is 0.0019 before normalizing the joint
grammar, or 9.05 bits per occurrence. An optional second name
`OBSERVE = COMP C MACHINE` at the same weight replaces
`TRAN (APP MACHINE d) z` by `APP (APP OBSERVE d) z`.
`Unified.observer_at` checks the argument order and `observer_bounds`
checks both separation bounds through three arguments. This candidate
is omitted from the rule delta.

The [cost script](../scripts/projection_costs.py) factors the exact
`machine` subtree from each table, including the simplified form in
the simplified table. It normalizes each vocabulary separately.
The following costs use the same simplified input trees across all
three grammars. They measure description length after factoring.
Search with the new names has not been measured.

| Goal | Base bits | With machine | With both names | Equality tag | Guards | Left body | Right body |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| List composition | 446.16 | 306.65 | 303.38 | 20.35 | 75.91 | 135.27 | 75.12 |
| Vector composition | 378.12 | 238.53 | 235.19 | 20.35 | 59.64 | 100.70 | 57.84 |
| Vector lookup after map | 359.61 | 220.01 | 216.66 | 20.35 | 59.64 | 89.72 | 50.30 |
| Addition commutativity | 510.60 | 231.31 | 224.50 | 20.35 | 124.76 | 39.68 | 46.52 |
| Irrationality, previous arithmetic | 823.68 | 544.62 | 538.05 | 20.35 | 124.76 | 382.83 | 16.68 |
| Mordell statement | 866.75 | 587.73 | 581.19 | 20.35 | 124.76 | 425.94 | 16.68 |
| Irrationality, compact | 739.72 | 460.60 | 453.97 | 20.35 | 124.76 | 298.81 | 16.68 |

The last four columns partition the machine-only cost up to rounding.
Guards include the outer observation applications and the compositions
introducing any inner observers on both sides. List and vector goals
contain two machine occurrences each. The arithmetic goals contain four.

### Shared arithmetic

The largest saving is doubling by adding a number to itself.
[Compact](../Hstar/Projection/Translation.lean) supplies the programs
used by both arithmetic interpretations. Here `W f x = f x x`
duplicates the argument and `F = K I` selects its second argument.

| Operation | Previous bits | New bits | Checked change |
| --- | ---: | ---: | --- |
| Numeral equality | 72.65 | 63.82 | Use `PAIR K (K F)` and `PAIR F` as the two selectors |
| Multiplication | 82.91 | 75.27 | Hold the first operand fixed and iterate addition on the second |
| Square | 92.72 | 90.30 | Control with `W` and the original multiplication |
| Square | 92.72 | 82.66 | Apply `W` to the alternative multiplication |
| Double | 102.13 | 47.07 | Apply `W` to addition |

`same_eq` and `square_eq` are equalities on arbitrary completed arguments
for the selector change and the original multiplication with `W`.
`read_product`, `read_diagonal` and `read_twice` establish the arithmetic
equations on numerals. `Compact.agrees` proves equivalence of the entire
guarded irrationality statement. The two membership descent proofs
now target the compact statement directly, using 49 distinct applications
with the machine named, down from 55. The control `sqrt2-legacy` keeps
the previous programs. Replacing arbitrary unguarded programs using
only numeral equations would be unsound.

### A sixth formula tag

A composition prefix gives a small verified saving on the expanded equality
tag. Replace `COMP K SUBS COMP PAIR f g` by `COMP B SUBS COMP PAIR f g`.
At an environment the two fields have values `x` and `y`, and the new
code is `B (PAIR x y)`. Applying it to identity recovers the pair.
Applying it to programs `s` and `t` gives `s t x y`. Constant selectors
distinguish this from a constant code, and identity and nested constant
selectors distinguish it from negation and conjunction.

[`ShortEquality.disjoint`](../Hstar/Pomagma/CompletedWorkZ2Ext.lean)
excludes all five existing tags. `Reads.unique` checks the six recursive
constructors, `conservative` preserves truth of every old well-formed
formula, and `valid` equates universal truth of the new tag with equality
of the programs. The machine grammar charges 20.35 bits for the old
prefix and 20.00 for the new one, saving 0.354 bits per occurrence.
This comparison uses the expanded spelling of `ZEQ`. Changing only
the outer prefix before simplification preserved this saving on every
goal in the table. The default presentation retains its five tags and
existing logical keys.

## Reproduction

Run the commands below from the repository root. The default inventory
uses the closed state certificate. Add `--local` for the conditional
version. Generate the machine definition once, then choose one of the
two 18-row additions.

```sh
lake build Hstar.Projection.MapProof Hstar.Projection.Handoff Hstar.Projection.Addition
lake build Hstar.HOL.Retraction Hstar.Projection.Casts Hstar.Projection.Streams
lake env lean --run scripts/projection_rules.lean
lake env lean --run scripts/projection_rules.lean --definitions > definitions.theory
lake env lean --run scripts/projection_rules.lean --delta > closed.theory
lake env lean --run scripts/projection_rules.lean --delta --local > local.theory
lake env lean --run scripts/projection_sizes.lean
lake env lean --run scripts/projection_sizes.lean --terms > terms.tsv
python3 scripts/projection_costs.py "$weights" terms.tsv
python3 scripts/projection_costs.py "$weights" terms.tsv --mode expanded
python3 scripts/projection_costs.py "$weights" terms.tsv --mode observe
python3 scripts/projection_costs.py "$weights" terms.tsv --breakdown lists vectors get-map sums sqrt2 mordell sqrt2-legacy
lake env leanchecker --verbose Hstar.Projection Hstar.Pomagma.CompletedWorkZ2Ext
lake test
```

Set `weights` to a grammar file with `NULLARY` and `BINARY` weight tables.
For paired costs, supply a third argument containing the simplified terms,
one label and prefix term per line separated by a tab, as in `terms.tsv`.
Include the `machine` row in both tables. The default mode names the
machine. In the breakdown, `tree_bits` prices one complete occurrence of a
subterm, while `root_bits` charges its outer symbol across all occurrences.
Sum only `root_bits` to recover the whole program cost without double counting.
