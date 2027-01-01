# Linked projection and binary rules

The linked theory has 33 checked clauses. Its binary presentation adds two
finite names, `MACHINE` and `LEVELS`, and no relations to the five-tag
vocabulary. The [printer](../scripts/projection_rules.lean) isolates
17 additional rows and one explicit congruence shortcut. Its two versions
differ only in how they express two trace laws.

## Checked interface

[Handoff](../Hstar/Projection/Handoff.lean) uses the linked assertion
`Representation.levels` throughout. This assertion combines eight callable
universes, recursion, numerical representation and the list link. Its
statement is unchanged. With the trace machine named, shortening
the shared fold reduces the packed sequent from 1,880 to 1,874 distinct
applications. The formula named by `LEVELS` alone has 1,867. The remaining
seven applications package the sequent with its truth antecedent.
The earlier 656-application premise has no computational links.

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
| Delta | 29–31 | State change, argument transposition and output change |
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
(substitution guarded by both target formulas). Row 31 is an unconditional
equation, exported with `ABSTRACT` for variable abstraction.

## Trace alternatives

The conditional rules are shorter but need the pair arguments to exist.
The closed sequents instead expose the variables to logical substitution.
`Handoff.certified` checks the closed theory and `Handoff.migrate` transfers
every proof from the local theory to it. This is a one-way proof
transformation. Finite search costs remain open.

| Row | Local equation | Closed sequent | Local tokens / characters | Closed tokens / characters |
| --- | --- | --- | ---: | ---: |
| 29 | State equation with paired transitions | `Unified.state` | 35 / 133 | 69 / 291 |
| 30 | Equality on paired arguments | `Unified.swap` | 59 / 232 | 83 / 371 |
| 31 | Output change | Same equation | 25 / 102 | 25 / 102 |

Counts omit the row number and status, and count the inference marker as
one token. The local rules require pairs for the transitions in row 29
and for the transition, output and test arguments in row 30.
Logical specialization of closed rules can still build such tuples.
Before printing, both certificates together share 77 distinct
applications with the machine named. In the local replays for lists,
vectors and addition respectively, constructing 1, 1 and 5 distinct pair
roots adds 4, 2 and 19 applications beyond the goals. Their 103, 87 and
371 proof steps each count a certified open conversion as one step.
They do not measure saturation depth.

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
| Multiplication program | 13 | 13 | 70 | 82.84 | 82.84 |
| List composition, previous fold | 56 | 42 | 115 | 499.57 | 492.12 |
| List composition | 52 | 38 | 111 | 453.06 | 446.16 |
| Vector composition | 48 | 34 | 110 | 385.02 | 378.12 |
| Lookup after map, Scott control | 52 | 38 | 113 | 428.91 | 411.41 |
| Lookup after map, vector | 48 | 34 | 109 | 384.27 | 359.61 |
| Addition commutativity, previous fold | 38 | 24 | 96 | 555.41 | 541.24 |
| Addition commutativity | 36 | 22 | 94 | 524.40 | 510.60 |
| Irrationality, previous fold | 75 | 61 | 132 | 954.56 | 931.09 |
| Irrationality of the square root of two | 69 | 55 | 126 | 846.03 | 823.68 |
| Mordell equation, statement only | 79 | 66 | 136 | 940.29 | 903.32 |

Map parameters are the left and right injections. Lookup uses the left
injection and identity output. The additional universal decidable
arithmetic statement (class $\Pi^0_1$) is $m^2+2\ne(n+4)^3$ for natural
numbers $m,n$. The offset excludes the small solution with cube base 3.
The script also prints controls with casts at intermediate operations.

## Reproduction

Run the commands below from the repository root. The default inventory
uses closed traces. Add `--local` for conditional traces. Generate the
two definitions once, then choose one of the two 18-row additions.

```sh
lake build Hstar.Projection.MapProof Hstar.Projection.Handoff Hstar.Projection.Addition
lake build Hstar.Projection.Casts Hstar.Projection.Streams Hstar.Projection.Descent Hstar.Projection.Polynomial
lake env lean --run scripts/projection_rules.lean
lake env lean --run scripts/projection_rules.lean --definitions > definitions.theory
lake env lean --run scripts/projection_rules.lean --delta > closed.theory
lake env lean --run scripts/projection_rules.lean --delta --local > local.theory
lake env lean --run scripts/projection_sizes.lean
lake env lean --run scripts/projection_sizes.lean --terms > terms.tsv
python3 scripts/projection_costs.py "$weights" terms.tsv
lake env leanchecker --verbose Hstar.Projection
lake test
```

Set `weights` to a grammar file with `NULLARY` and `BINARY` weight tables.
For paired costs, supply a third argument containing the simplified terms,
one label and prefix term per line separated by a tab, as in `terms.tsv`.
