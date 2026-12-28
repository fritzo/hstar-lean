# Proof Discovery and Proof-Theoretic Lower Bounds (`PA` and `ID_1`)

Three checked Lean 4 modules close the operational Ackermann proof-discovery experiment
and establish formal proof-theoretic lower bounds for the relational Horn calculus in
`Hstar.Observation.Completion`: a problem-independent term-invention and saturation
procedure automatically discovers totality proofs across four benchmarks (including
Ackermann from its three operational axioms alone), `RelProof` faithfully interprets
full classical first-order Peano Arithmetic (`PA`), and adding two 1-variable least-fixed-point
rules overcomes a proved branching obstruction in accessibility-based `ig` to interpret
the full theory `ID_1` of non-iterated positive inductive definitions.

## Overview and modules

All results build directly on [`doc/residual-hyperdoctrine.md`](residual-hyperdoctrine.md)
and [`Hstar/Oracle/RelationalHorn.lean`](../Hstar/Oracle/RelationalHorn.lean) with zero
`sorry`, zero warnings, and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`):

| Module | Role | Flagship theorems |
| --- | --- | --- |
| [`Hstar/Oracle/DomainDiscovery.lean`](../Hstar/Oracle/DomainDiscovery.lean) | Layer-II algebraic shortcuts, generic `inventUniverse` + verified `saturateFast`, four-benchmark discovery, fuel-vs-unprovability separation | `domCompForall`, `ackShortProof`, `discover_sound`, `ackermann_discovered`, `ackFix_total_discovered`, `ackermann_fuel3_false`, `add_discovered`, `countdown_discovered`, `seqComp_discovered`, `partial_unprovable`, `partial_never_discovered` |
| [`Hstar/Oracle/PeanoInterpretation.lean`](../Hstar/Oracle/PeanoInterpretation.lean) | Formal interpretation of classical first-order `PA` in `RelProof paTheory` with internal totality/functionality of `+` and `*` | `paTheory_models`, `addRelIsFun`, `mulRelIsFun`, `translateTermIsFun`, `translateFormSubst`, `interpretPA`, `translateForm_prop_iff`, `pa_sound_in_completion` |
| [`Hstar/Oracle/PositiveInductive.lean`](../Hstar/Oracle/PositiveInductive.lean) | Exact branching obstruction for `D /\ Box_R`, semantic `lfpClass` repair in `Completion`, minimal 2-rule `MuProof`, and full `ID_1` interpretation | `relBoxIn_preserves_iInf`, `disjunctive_not_box_representable`, `existential_not_box_representable`, `lfpClass_closed`, `lfpClass_induct`, `lfpClass_eq_igPred`, `MuProof.sound`, `interpretID1`, `translateID1_prop_iff`, `id1_sound_in_completion` |

## Part I: Algebraic shortcuts and generic proof discovery

Conservatively compiled Layer-II shortcuts compress the operational Ackermann proof to
17 steps and 26 subterms, and a problem-independent invention-plus-saturation pipeline
(`discover`) finds the proof automatically from the axioms and goal alone.

### Conservatively compiled shortcuts

Eight general-purpose Layer-II laws in [`Hstar/Oracle/DomainDiscovery.lean`](../Hstar/Oracle/DomainDiscovery.lean)
compile directly into Layer I `RelProof` without adding Layer-I axioms:

- `domCompForall`: `param (forallX (dom S)) /\ dom R <= dom (fcomp R S)` (eliminates both
  existential inverse-image `dia` terms from Ackermann's nested recursive call).
- `domRestrictGraph`: `P <= dom (restrict P (graphX m))`.
- `domRestrictForallInst`: `P /\ param (forallX (dom R)) <= dom (restrict P (reidxX m R))`.
- `domReidxIForall`: `param U <= dom (reidxI m R) -> U <= reidx m (forallX (dom R))`.
- `natForallInduct`: `param zero <= P /\ forallX P <= reidx succ (forallX P) -> top <= P`.
- `paramMono`, `domCompTotal`, and `domCompGraph`.

Applying these shortcuts reduces the operational Ackermann proof across every metric
(all checked by `rfl` in the Lean kernel):

| Derivation | Steps | Predicate width | Subterms | Extra terms `W_{D0}` | Max extra bits `B_{D0}` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `AckermannOperational` (Layer I) | 413 | 193 | 273 | -- | -- |
| `AckermannDomain` (Layer II baseline) | 42 | 33 | 37 | 24 | 31 |
| `ackShortProof` (Layer II + shortcuts) | **17** | **20** | **26** | **13** | **31** |
| Nested step alone (`deriveAckAx3` -> `ackDomAx3` -> `ackShortAx3`) | 119 -> 11 -> **6** | 70 -> 10 -> **6** | 129 -> 15 -> **13** | -- | -- |

### Problem-independent invention and four-benchmark evaluation

`inventUniverse` grows a `TermUniverse` solely from the syntactic subterms of the input
theory `Gamma` and goal `(src, tgt)` via algebraic completion (domains of relations,
`forallX` closures, parameter lifting, successor reindexing, and `param zero` /
`param (forallX ...)` conjunction templates), with no reference to `ackDomProof`,
`ackFullUniverse`, or problem-specific invariants. `saturateFast` runs verified forward
chaining (`saturateFast_sound`, `discover_sound`) over the generated vocabulary.

| Benchmark | Theorem | Init vocab | Gen vocab (rels/preds/ipreds) | Max bits | Min round | Fixed-point round | Derived facts at discovery |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| Operational Ackermann | `ackermann_discovered` | 15 | 37 (8 / 25 / 4) | 31 | 4 | 6 | 286 |
| Recursive addition | `add_discovered` | 12 | 28 (6 / 18 / 4) | 26 | 3 | 5 | 214 |
| Recursive countdown | `countdown_discovered` | 11 | 27 (6 / 17 / 4) | 26 | 2 | 5 | 193 |
| Sequential composition | `seqComp_discovered` | 21 | 58 (13 / 37 / 8) | 29 | 4 | 7 | 979 |

Fuel exhaustion is explicitly distinguished from permanent failure:

- **Fuel exhaustion (`ackermann_fuel3_false`):** `discover 3 ackDomTheory (.top, ackT) = false`,
  whereas round 4 succeeds (`ackermann_discovered`), yielding `ackFix_total_discovered`.
- **Permanent unprovability (`partial_unprovable`, `partial_never_discovered`):** dropping the
  base case from `countdownTheory` makes totality semantically false (witnessed by `emptyRelEnv`),
  so `IsEmpty (DomProof partialTheory .top (.dom countR))` and `discover n partialTheory ... = false`
  for every fuel budget `n : Nat`.

## Part II: Formal interpretation of Peano Arithmetic (`PA`)

[`Hstar/Oracle/PeanoInterpretation.lean`](../Hstar/Oracle/PeanoInterpretation.lean)
compiles arbitrary derivations `d : PADeriv phi` in classical first-order Peano Arithmetic
(including arbitrary-parameter induction) into syntactic derivations
`RelProof paTheory (.top (natVec n)) (translateForm phi)` with exact semantic
faithfulness in `Hstar.Observation.Completion`.

### Exact axiom accounting

- **Minimal extensions to [`Hstar/Oracle/RelationalHorn.lean`](../Hstar/Oracle/RelationalHorn.lean):**
  zero new `RType`, `RMor`, or `RPred` constructors; only two 0-premise hyperdoctrine rules
  were added to `RelProof`:
  1. `pullBotL`: `pull m (bot B) <= bot A` (pullback preserves falsum),
  2. `eqProd`: `(pull eqProdL (eq A)) /\ (pull eqProdR (eq B)) <= eq (prod A B)` (componentwise
     pair equality, which completes Lawvere equality with arbitrary parameters via `eqSubstOn`).
  In addition, `natProdSndInduct` was generalized polymorphically to `natParamSndInduct` over
  arbitrary parameter contexts `A : RType`, still derived internally from `igInduct`.
- **Ground certificates in `paTheory` (`paTheory_length = 14`):**
  - 2 Peano structural certificates (`peanoTheory`: exhaustion and `ig` generation),
  - 2 zero-constant certificates (`zero(0)` and `zero(n) -> n = 0`),
  - 2 successor constructor certificates (`succ(n) != 0`, `succ(m) = succ(n) -> m = n`),
  - 8 recursive defining equations (4 biconditionals) for `addRel` and `mulRel`.
- **Derived purely internally inside `RelProof paTheory` (zero axioms):**
  - Totality and functionality of `addRel`, `mulRel`, and every `PATerm` (`addRelIsFun`,
    `mulRelIsFun`, `translateTermIsFun`) proved via `natParamSndInduct`,
  - Parallel relational substitution (`translateFormSubst`, `translateFormSubst0`),
  - Classical first-order logic, Lawvere equality with parameters, and full parameterized
    Peano induction (`interpretPA`).
- **Metatheory role:** Lean supplies the syntax of `PADeriv`, the recursive translation
  `interpretPA`, and the standard model validation `paTheory_models` + `translateForm_prop_iff`
  + `pa_sound_in_completion`. No Lean induction or semantic side condition appears inside
  the resulting `RelProof paTheory` derivation.

## Part III: Positive inductive definitions (`ID_1`) -- obstruction, repair, and interpretation

[`Hstar/Oracle/PositiveInductive.lean`](../Hstar/Oracle/PositiveInductive.lean) proves
that accessibility transformers `D /\ Box_R Q` cannot directly represent disjunctive or
existential positive operators on `Nat`, introduces the minimal semantic and syntactic
repair (`lfpClass` and 2-rule `MuProof`), and compiles arbitrary `ID_1` derivations into
`MuProof`.

### Exact branching obstruction for `D /\ Box_R`

Every accessibility transformer `boxOpProp D R Q x := D x /\ forall y, R (x, y) -> D y -> Q y`
preserves arbitrary non-empty intersections (`relBoxIn_preserves_iInf`). Consequently,
neither binary disjunctive branching nor existential branching is directly representable
as `D /\ Box_R` on `Nat` without enlarging the state space:

- `disjunctive_not_box_representable`: `Q (n + 1) \/ Q (n + 2)` is not equivalent to
  `boxOpProp D R Q n` for any `D : Nat -> Prop` and `R : Nat x Nat -> Prop`.
- `existential_not_box_representable`: `exists k, Q (n + k + 1)` is not equivalent to
  `boxOpProp D R Q n` for any `D : Nat -> Prop` and `R : Nat x Nat -> Prop`.

### Minimal repair and `ID_1` interpretation

1. **Semantic repair in `Completion` (`lfpClass`):** For any `DiscreteTestable alpha` and
   monotone predicate transformer `Phi : (alpha -> Prop) -> (alpha -> Prop)`, `lfpClass T Phi`
   realizes the Knaster-Tarski least fixed point `lfpProp Phi` as a `Classifies` predicate
   (`classifies_lfpClass`, `lfpClass_closed`, `lfpClass_induct`) and strictly subsumes `igPred`
   (`lfpClass_eq_igPred`).
2. **Minimal syntactic repair (`MuProof`):** Extends `RelProof paTheory` with only two rules
   for each syntactically positive unary operator `Phi : PosForm 1` on `.nat`:
   - `muClosed Phi`: `applyPosOp Phi (lfpAtom Phi) <= lfpAtom Phi` (0 variables),
   - `muInduct Phi`: `applyPosOp Phi q <= q -> lfpAtom Phi <= q` (1 variable `q : RPred .nat`).
   Soundness in `Hstar.Observation.Completion` is proved in `MuProof.sound`.
3. **Full `ID_1` interpretation (`interpretID1`):** Arbitrary-parameter `ID_1` induction
   (`(forall x, Phi(Q, x) -> Q(v, x)) -> forall x, I_Phi(x) -> Q(v, x)`) is derived
   syntactically from unparameterized 1-variable `MuProof.muInduct` by setting
   `q(x) := forall v, H(v) -> Q(v, x)` and transporting positive monotonicity across
   `instPosAuxOfPos`. Together with full PA induction over `ID1Form`, this yields
   `interpretID1`, exact semantic faithfulness (`translateID1_prop_iff`), and
   `id1_sound_in_completion`.

### Honest scope and next targets

- `interpretPA` establishes full first-order `PA` strength for `RelProof paTheory` itself.
- `interpretID1` establishes full non-iterated `ID_1` strength for the 2-rule extension
  `MuProof` over `RelProof paTheory` (not for unmodified `ig`-only `RelProof`, whose direct
  branching obstruction on `Nat` is isolated by `disjunctive_not_box_representable`).
- Higher theories (`ACA_0`, `ATR_0`, iterated `ID_<alpha>`, and Feferman's explicit
  mathematics with internal classification names) remain open next targets; no ordinal
  bounds are claimed beyond the formally interpreted theories `PA` and `ID_1`.

## Verification commands

```sh
lake build Hstar.Oracle.DomainDiscovery Hstar.Oracle.PeanoInterpretation Hstar.Oracle.PositiveInductive
lake env leanchecker Hstar.Oracle.DomainDiscovery
lake env leanchecker Hstar.Oracle.PeanoInterpretation
lake env leanchecker Hstar.Oracle.PositiveInductive
lake test
```
