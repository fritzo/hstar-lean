# Residual algebra, Boolean hyperdoctrine, and finite Horn derivations in `Completion`

Four checked Lean 4 modules transport the Galois adjunction `app f ⊣ ruleStep Set.univ f`
to `Classifies` predicates, recovering the complete Boolean hyperdoctrine (`bot`, `top`,
`and`, `or`, `impl`, `neg`, substitution, `exists`, `forall`, Frobenius reciprocity,
Beck-Chevalley, and quantifier-free `IG` induction) from a single residual adjunction
`diamondOp ⊣ boxOp`. A finite, `<= 3`-variable Horn calculus (`HProof`) is proved sound
in `Hstar.Observation.Completion`, separated from full semantic truth via `inductiveSup_hard`,
and benchmarked by deriving totality of the pure SKJ Ackermann combinator `ackFix` in
54 steps across 29 distinct predicate E-classes.

## Overview and modules

Each module builds directly on [`doc/inductive-domains.md`](inductive-domains.md) and
[`Hstar/Oracle/ExplicitMath.lean`](../Hstar/Oracle/ExplicitMath.lean) without duplicating
existing oracle machinery:

| Module | Main definitions and theorems |
| --- | --- |
| [`Hstar/Oracle/ResidualAlgebra.lean`](../Hstar/Oracle/ResidualAlgebra.lean) | `allBoxes`, `pureBoxes`, `toEnum`, `bindC_residual`, `diamondOp`, `boxOp`, `RepresentsTrans₂`, `transOfRel₂`, `classifies_diamondOp_masked`, `classifies_boxOp_masked`, `diamondOp_boxOp_adjunction`, `boxRel`, `igClass_box_eq`, `igClass_box_closed`, `igClass_box_induct`, `zeroClass`, `natPredTrans`, `igClass_natPred_eq_top`, `nat_algebraic_induct`. |
| [`Hstar/Oracle/PredicateAlgebra.lean`](../Hstar/Oracle/PredicateAlgebra.lean) | `botClass`, `topClass`, `idTrans`, `implClass`, `negClass`, `and_impl_adjunction`, `negClass_negClass`, `or_negClass_eq_top`, `and_negClass_eq_bot`, `pullbackClass_*`, `pushTrans`, `existsClass`, `exists_pullback_adjunction`, `exists_frobenius`, `fiberTrans`, `forallClass`, `pullback_forall_adjunction`, `existsFst_pullFst_adj`, `pullFst_forallFst_adj`, `beckChevalley_forallFst`, `beckChevalley_existsFst`, `natProd_snd_induct`. |
| [`Hstar/Oracle/HornCalculus.lean`](../Hstar/Oracle/HornCalculus.lean) | `HType`, `HMor`, `HPred`, `MorKey`, `PredKey`, `SemEnv`, `HProof` (`<= 3` free variables per rule), `HProof.steps`, `HProof.nodeKeys`, `HProof.width`, `HProof.sound`, `HProof.lem`, `HProof.boxMono`, `HProof.igSubset`, `HProof.igIterSubset`, `HProof.natLexInduct`, `semantic_truth_not_re`. |
| [`Hstar/Oracle/AckermannDerivation.lean`](../Hstar/Oracle/AckermannDerivation.lean) | `ackTheory` (3 ground 1-step axioms), `ackTotalityProof`, `ackTotalityProof_steps` (`54`), `ackTotalityProof_width` (`29`), `ackEnv`, `ackModels` (1-step unfolding, zero `Acc` induction), `ackFix_total_from_horn`. |
| [`Hstar/Oracle/RelationAlgebra.lean`](../Hstar/Oracle/RelationAlgebra.lean) | `pairMor`, `swapMor`, `diagMor`, `eqClass`, `eqClass_refl`, `eqClass_leibniz`, `graphClass`, `converseClass`, `relComp`, `relComp_assoc`, `relDiamond`, `relBox`, `relDiamond_relBox_adj`, `relTrans`, `representsTrans_relTrans`, `igPred`, `boxRel_relTrans_eq_relBox`, `igPred_box_eq`, `igPred_box_induct`, `classifies_igPred_with_ig_rel`, `evalClass`, `totalClass`, `relComp_evalClass_le`, `evalClass_functional`, `evalClass_of_total`. |
| [`Hstar/Oracle/RelationalHorn.lean`](../Hstar/Oracle/RelationalHorn.lean) | `RType`, `RMor`, `MorEq`, `MorEq.sound`, `RPred` (first-class `ig d r`, zero external relation table), `RelProof` (zero Lean `Prop` side conditions, zero built-in Peano induction primitives), `RelProof.steps`, `RelProof.predWidth`, `RelProof.termWidth`, `RelProof.sound`, derived `relDiamondBoxIntro`/`Elim`, `graphTotal`, `peanoTheory`, derived `natInduct`, `natProdSndInduct`, `natLexInduct`. |
| [`Hstar/Oracle/AckermannOperational.lean`](../Hstar/Oracle/AckermannOperational.lean) | `evalAck`, `totAck := existsFst evalAck`, `stepInner`, `ackOpTheory` (2 Peano certificates + 3 pure operational `evalAck` rules via `graph` and `stepInner ; evalAck`), `deriveAckAx1`/`2`/`3`, `ackOpTotalityProof`, `ackOpModels`, `ackFix_total_from_op_horn`, kernel `rfl` metrics (`steps = 413`, `predWidth = 193`, `termWidth = 273`). |
| [`Hstar/Oracle/DomainAlgebra.lean`](../Hstar/Oracle/DomainAlgebra.lean) | Layer-II fibered domain algebra (`IMor`, `IPred`, `FPred`, `FRel`, `DomProof`, `IDomProof`, `FRelProof`) with `dom`, `fcomp`, `restrict`, `dia`, parameterized induction `natParamInduct`, conservative compilation to Layer I (`DomProof.compile`), `DomProof.sound`, and kernel-reducible width/rarity metrics (`steps`, `predWidth`, `termWidth`, `extraWidth`, `maxBits`, `extraMaxBits`). |
| [`Hstar/Oracle/AckermannDomain.lean`](../Hstar/Oracle/AckermannDomain.lean) | Second operational Ackermann proof (`ackDomTheory`, `ackDomAx1`/`2`/`3`, `ackDomProof`, `ackDomModels`, `ackFix_total_from_domain_algebra`) compressing `deriveAckAx3` from 119→11 steps (129→15 subterms) and full operational Ackermann from 413→42 steps (273→37 subterms, `W_{D0} = 24`, `B_{D0} = 31` bits). |
| [`Hstar/Oracle/DomainSaturation.lean`](../Hstar/Oracle/DomainSaturation.lean) | Verified matrix-backed forward-chaining saturator (`saturate`, `saturate_sound`), kernel-checked automated discovery of Ackermann totality in 6 rounds with zero proof instructions (`ackFull_saturated`, `ackFix_total_from_saturation`), and kernel-checked invention ablations (`ablation_no_forall_fails`, `ablation_no_dia_fails`, `ablation_no_diaParam_fails`, `ablation_no_domE'_fails`). |
| [`Hstar/Oracle/DomainDiscovery.lean`](../Hstar/Oracle/DomainDiscovery.lean) | Eight conservatively compiled Layer-II shortcuts (`domCompForall`, `natForallInduct`, etc.) compressing operational Ackermann to 17 steps / 26 subterms (`ackShortProof`), plus generic `inventUniverse` + `discover` verified across four benchmarks (`ackermann_discovered`, `add_discovered`, `countdown_discovered`, `seqComp_discovered`) and semantic unprovability (`partial_never_discovered`). See [`doc/proof-discovery-and-strength.md`](proof-discovery-and-strength.md). |
| [`Hstar/Oracle/PeanoInterpretation.lean`](../Hstar/Oracle/PeanoInterpretation.lean) | Full syntactic interpretation of classical first-order Peano Arithmetic (`interpretPA`) in `RelProof paTheory` (14 ground sequents, internal totality/functionality of `+` and `*`), with exact semantic faithfulness (`translateForm_prop_iff`, `pa_sound_in_completion`). See [`doc/proof-discovery-and-strength.md`](proof-discovery-and-strength.md). |
| [`Hstar/Oracle/PositiveInductive.lean`](../Hstar/Oracle/PositiveInductive.lean) | Branching obstruction for `D /\ Box_R` (`disjunctive_not_box_representable`, `existential_not_box_representable`), semantic `lfpClass` repair in `Completion` (`lfpClass_eq_igPred`), minimal 2-rule `MuProof` (`MuProof.sound`), and full `ID_1` interpretation (`interpretID1`, `id1_sound_in_completion`). See [`doc/proof-discovery-and-strength.md`](proof-discovery-and-strength.md). |

## One residual adjunction generates the entire predicate algebra

Every logical connective, quantifier, and inductive-generation rule on `Classifies`
predicates arises as an instance of the single classification adjunction
`diamondOp_boxOp_adjunction`:

```text
diamondOp T1 T2 (comp (boxMask T2.cast d) (bindC trans)) p <= q
    <->
p <= boxOp T1 T2 (comp (boxMask T2.cast d) (bindC trans)) q
```

Here `toEnum` converts a classification `p` into its boxed enumeration
`pureBoxes T P`, and `classifyEnum` converts a boxed enumeration back into a
`Classifies` predicate, cleanly handling partial (`BOT`) and error (`TOP`)
behaviors via `domPartials` and `boxMask`. Instantiating `trans` yields all five
algebraic operations:

| Operation | Choice of `trans` and mask `d` | Resulting algebraic law | Lean theorem |
| --- | --- | --- | --- |
| Relativized `IG` box `Box_{d,R}` | `RepresentsTrans T R trans`, mask `d` | `S d (boxRel T d trans q) <= q -> igClass T d trans <= q` | `igClass_box_induct` |
| Heyting / Boolean implication `p => q` | `idTrans T` (identity relation), mask `p` | `S r p <= q <-> r <= implClass T p q`, `negClass (negClass p) = p` | `and_impl_adjunction`, `negClass_negClass` |
| Existential quantification `exists_f p` | `pushTrans T1 m` (forward graph of `m`) | `existsClass T1 T2 m p <= q <-> p <= pullbackClass T1 m q` | `exists_pullback_adjunction` |
| Universal quantification `forall_f p` | `fiberTrans T1 T2 phi` (inverse fibers of `phi`) | `pullbackClass T1 m q <= p <-> q <= forallClass T1 T2 phi p` | `pullback_forall_adjunction` |
| Substitution & Beck-Chevalley | `fstProj`, `prodMapL`, `prodMapR` | `forallFst (pullback (prodMapL m) p) = pullback m (forallFst p)` | `beckChevalley_forallFst`, `beckChevalley_existsFst` |

In particular, `igClass_box_induct` completely eliminates the quantified
progressiveness premise of `ExplicitMath.igClass_induct`, compressing inductive
generation to two quantifier-free Horn inequalities (`igClass_box_closed` and
`igClass_box_induct`).

## Finite Horn calculus and deductive-vs-semantic separation

`HProof` in [`Hstar/Oracle/HornCalculus.lean`](../Hstar/Oracle/HornCalculus.lean)
is a finite, decidably checkable syntactic Horn calculus whose rules use at most
3 free variables each:

- **Propositional & Boolean laws:** reflexivity, transitivity, `top`, `bot`,
  `and` (`S`), `or` (`J`), `impl` (`and_impl_adjunction`), and double-negation
  elimination (`dne`), from which excluded middle `HProof.lem` is derived.
- **Substitution & quantifiers:** pullback monotonicity and functoriality,
  `existsFst ⊣ pull fst`, `pull fst ⊣ forallFst`, and `beckChevalleyForall`.
- **Inductive generation & induction:** `diamondRel ⊣ boxRel`, `igClosed`,
  `igInduct` (supporting arbitrary iterated `ig r2 (ig r1 d)` and deriving
  `HProof.boxMono`, `HProof.igSubset`, `HProof.igIterSubset`), plus algebraic
  single-coordinate induction (`natInduct`, `natProdSndInduct`) backed by
  `igClass_box_induct`.
- **Soundness (`HProof.sound`):** Every syntactic derivation `HProof Γ p q`
  validates `p.sem env <= q.sem env` in `Completion` for any model `Models env Γ`.
- **Formal separation (`semantic_truth_not_re`):** Because `inductiveSup_hard`
  detects the non-hyperarithmetical coanalytic set `Trees.tableIndex`, no
  recursively enumerable proof system (hence no finite Horn calculus) can capture
  all semantic inequalities of `Completion`.

This explicitly separates semantic strength (full `Completion`, `Pi^1_1`-hard),
representational strength (`HPred` expressions over classical first-order
arithmetic and finite-depth iterated `IG`), and deductive strength (derivations
in `HProof`).

## Ackermann totality width benchmark

[`Hstar/Oracle/AckermannDerivation.lean`](../Hstar/Oracle/AckermannDerivation.lean)
derives totality of the pure SKJ Ackermann combinator `Restricted.ackFix` inside
`HProof` without any Lean `Acc` or `WellFounded` induction:

1. **Three ground 1-step axioms (`ackTheory`):**
   - `pull fst zero <= ackTot` (base row `(0, n)`),
   - `pull snd zero & pull toOne ackTot <= pull stepFst ackTot` (zero column `(m + 1, 0)`),
   - `pull fst (forallFst ackTot) & pull stepFst ackTot <= pull stepSnd (pull stepFst ackTot)` (successor step `(m + 1, n + 1)`).
   Each axiom is validated by a single unfolding of `ackFix` (`ackModels`).
2. **Purely syntactic derivation (`ackTotalityProof`):** Applies the reusable
   derived schema `HProof.natLexInduct` (combining inner 2nd-coordinate induction
   on `pull fst (forallFst ackTot) => pull stepFst ackTot`, Beck-Chevalley on
   `forallFst`, and outer 1st-coordinate Peano induction) to derive
   `top <= ackTot`.
3. **Semantic consequence (`ackFix_total_from_horn`):** Applying `HProof.sound`
   directly yields `forall m n, exists k, ackFix (num m, num n) = num k`.
4. **Kernel-checked proof metrics:** Using unindexed structural keys (`PredKey`
   with kernel-reducible `DecidableEq`), both metrics are checked by `rfl` in
   the Lean kernel:
   - `ackTotalityProof_steps : ackTotalityProof.steps = 54 := rfl`
   - `ackTotalityProof_width : ackTotalityProof.width = 29 := rfl`

Thus the baseline nested-induction totality proof of Ackermann requires **29
distinct predicate expressions** and **54 Horn rule applications** (all with
`<= 3` free variables).

## First-class relation algebra and operational Ackermann benchmark

Three follow-up modules internalize binary relations as predicates on products
(`Rel(A, B) = Pred(A × B)`), remove external relation tables, metatheoretic
morphism-equality side conditions, and built-in Peano induction primitives from
the Horn calculus, and derive all three Ackermann totality clauses internally
from 1-step operational evaluation rules of `ackFix`.

1. **First-class relation algebra ([`RelationAlgebra.lean`](../Hstar/Oracle/RelationAlgebra.lean)):**
   - Derives `converseClass`, `relComp` (`relComp_assoc`, `relComp_eq_left`,
     `relComp_eq_right`, `converse_relComp`), and `relDiamond ⊣ relBox`
     (`relDiamond_relBox_adj`) inside the predicate algebra.
   - Constructs a uniform completed combinator `relTrans T r` turning any
     first-class relation `r : Pred(A × A)` into a predecessor transition
     (`representsTrans_relTrans`), proves `boxRel T d (relTrans T r) q = relBox T T (S r (pullSnd d)) q`
     (`boxRel_relTrans_eq_relBox`), and lifts `IG(D, R)` to `igPred T d r`
     (`igPred_box_eq`, `igPred_box_induct`), supporting internal nesting where
     the relation itself depends on an earlier `igPred`
     (`classifies_igPred_with_ig_rel`).
   - Defines general program evaluation `evalClass T₁ T₂ f` and derived totality
     `totalClass T₁ T₂ f = existsFst (evalClass T₁ T₂ f)`, proving unconditional
     composition (`relComp_evalClass_le`), functionality (`evalClass_functional`),
     and graph agreement on total programs (`evalClass_of_total`).
2. **External-table-free relational Horn calculus ([`RelationalHorn.lean`](../Hstar/Oracle/RelationalHorn.lean)):**
   - `RelEnv` interprets only atomic predicates; `RPred.ig d r` accepts any
     first-class relation `r : RPred (A × A)`.
   - Replaces `pullMorEq (m₁.fn = m₂.fn)` with a finite syntactic Cartesian
     equational judgment `MorEq` (`MorEq.sound`).
   - Derives `relDiamond ⊣ relBox` (`relDiamondBoxIntro`/`Elim`), morphism graph
     totality (`graphTotal`), Peano induction (`RelProof.natInduct`, from
     `igInduct` + Lawvere equality `eqSubst` + 2 ground Peano certificates in
     `peanoTheory`), second-coordinate induction (`RelProof.natProdSndInduct`),
     and nested lexicographic induction (`RelProof.natLexInduct`) syntactically.
3. **Operational Ackermann benchmark ([`AckermannOperational.lean`](../Hstar/Oracle/AckermannOperational.lean)):**
   - Starts from `evalAck` (`evalClass (Nat × Nat) Nat ackFix`) with derived
     `totAck := existsFst evalAck` and three 1-step operational unfolding rules
     (`ackFix(0, n) = n + 1` via `graph succSndMor`, `ackFix(m + 1, 0) = ackFix(m, 1)`,
     and `ackFix(m + 1, n + 1) = ackFix(m, ackFix(m + 1, n))` via relational
     composition `stepInner ; evalAck`), validated with zero `∀` or totality
     premises (`ackOpModels`).
   - Derives all three totality clauses internally (`deriveAckAx1`,
     `deriveAckAx2`, `deriveAckAx3`), proves `top ≤ totAck` (`ackOpTotalityProof`),
     and concludes `ackFix_total_from_op_horn` via `RelProof.sound`.

### Proof-economy comparison (steps, predicate width, full subterm width)

Using a compressed 4-way Patricia trie (`QuadTrie`) over prefix-free structural
keys, both endpoint predicate width (`predWidth`) and full subterm width
(`termWidth`, counting every distinct sub-predicate and sub-morphism) are
checked in the Lean kernel by `rfl`:

| Derivation | Rule steps (`steps`) | Predicate width (`predWidth`) | Full subterm width (`termWidth`) |
| --- | ---: | ---: | ---: |
| Baseline `ackTotalityProof` (3 totality axioms, primitive `natInduct`/`natProdSndInduct`) | 54 | 29 | — |
| `deriveAckAx1` (operational `ack_zero` + `graphTotal` → base row totality) | 42 | 26 | 43 |
| `deriveAckAx2` (operational `ack_succ_zero` + Beck-Chevalley `∃` → zero-col totality) | 32 | 22 | 38 |
| `deriveAckAx3` (operational `stepInner ; evalAck` + Frobenius `∃` + `∀` counit → nested-call totality) | 119 | 70 | 129 |
| Induction core only in `RelHorn` (3 totality axioms, derived `natInduct`/`natProdSndInduct` from `igInduct`) | 209 | 94 | 110 |
| **Full end-to-end `ackOpTotalityProof`** (Layer I operational `evalAck` + derived `natInduct` from `igInduct`) | **413** | **193** | **273** |
| **Layer II `ackDomAx3`** (`E' ;_I E <= s_X* E'` via `domCompR` + `diaParam` + `diaMono`) | **11** | **10** | **15** |
| **Layer II `ackDomProof`** (full operational Ackermann, conservatively compiled to Layer I: 409 L1 steps, `W_{D0} = 24`, `B_{D0} = 31` bits) | **42** | **33** (27 pred + 6 rel) | **37** (`13` base + `24` extra) |

## Layer II fibered domain algebra and verified forward saturation

Three additional modules split foundational minimality (Layer I) from proof
economy (Layer II) and validate automated proof discovery by forward chaining:

1. **Fibered domain algebra & conservative compiler ([`DomainAlgebra.lean`](../Hstar/Oracle/DomainAlgebra.lean)):**
   - Introduces `Nat`-indexed relations `FRel` (`(I × X) × Y`) and predicates
     `FPred` (`I × X`), `IPred` (`I`) with domain `dom R`, fibered sequential
     composition `fcomp R S`, input restriction `restrict P R`, and existential
     inverse image `dia R Q`, satisfying:
     `dom (fcomp R S) = dia R (dom S)`, `dom (restrict P R) = P ∧ dom R`,
     `top <= dom (graphX m)`, and `param U ∧ dom R <= dia R (param U)`.
   - Every Layer-II rule (including `natInduct` and parameterized
     `natParamInduct`) is **conservatively compiled** into Layer I `RelProof`
     (`DomProof.compile`), making soundness in `Completion` (`DomProof.sound`)
     a 1-line corollary of `RelProof.sound`.
2. **Second operational Ackermann proof ([`AckermannDomain.lean`](../Hstar/Oracle/AckermannDomain.lean)):**
   - States the 3 operational 1-step rules of `ackFix` without witnesses or
     totality predicates: `param zero ◁ graphX succ <= E`,
     `zeroX ◁ reidxX (const 1) E <= E'`, and `E' ;_I E <= reidxX succ E'`
     (`ackDomModels`).
   - Compresses the nested recursive call step from 119 steps / 129 subterms
     (`deriveAckAx3`) to **11 steps / 15 subterms** (`ackDomAx3`), and the full
     end-to-end operational totality proof to **42 steps / 37 subterms**
     (`W_{D0} = 24` additional terms beyond the 13 base axiom subterms; max
     structural rarity `B_{D0} = 31` bits; expanding to 409 Layer-I steps via
     `ackDomProof.compile`).
3. **Verified forward-chaining saturation & ablation study ([`DomainSaturation.lean`](../Hstar/Oracle/DomainSaturation.lean)):**
   - Implements a general-purpose Boolean-matrix forward saturator (`saturate`)
     with machine-checked soundness (`saturate_sound`).
   - Given only the 3 operational axioms of `ackDomTheory` and the 37 subterms
     of `ackDomProof` (`ackFullUniverse`, zero proof instructions), saturation
     automatically derives `top <= dom E` and reaches its exact fixed point at
     **round 6** (`11` relation facts, `204` predicate facts, `14` parameter
     facts), kernel-certified by `ackFull_saturated` and yielding
     `ackFix_total_from_saturation`.
   - Single-term ablation across all 24 additional subterms shows that **all 24
     out of 24** extra subterms are strictly necessary at convergence; four key
     inventions — the outer induction invariant `∀_X (δ E)`
     (`ablation_no_forall_fails`), existential inverse image `⟨E'⟩(δ E)`
     (`ablation_no_dia_fails`), parameter-pulled image `⟨E'⟩(π_I*(∀_X (δ E)))`
     (`ablation_no_diaParam_fails`), and shifted row domain `δ E'`
     (`ablation_no_domE'_fails`) — are pinned by kernel `rfl`.

## Review

```sh
lake build Hstar.Oracle.ResidualAlgebra Hstar.Oracle.PredicateAlgebra Hstar.Oracle.HornCalculus Hstar.Oracle.AckermannDerivation Hstar.Oracle.RelationAlgebra Hstar.Oracle.RelationalHorn Hstar.Oracle.AckermannOperational Hstar.Oracle.DomainAlgebra Hstar.Oracle.AckermannDomain Hstar.Oracle.DomainSaturation
lake env leanchecker Hstar.Oracle.DomainAlgebra
lake env leanchecker Hstar.Oracle.AckermannDomain
lake env leanchecker Hstar.Oracle.DomainSaturation
lake test
```
