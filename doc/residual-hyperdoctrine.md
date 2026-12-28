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

Thus the full nested-induction totality proof of Ackermann requires only **29
distinct predicate E-classes** and **54 Horn rule applications** (all with
`<= 3` free variables).

## Review

```sh
lake build Hstar.Oracle.ResidualAlgebra Hstar.Oracle.PredicateAlgebra Hstar.Oracle.HornCalculus Hstar.Oracle.AckermannDerivation
lake env leanchecker Hstar.Oracle.ResidualAlgebra
lake env leanchecker Hstar.Oracle.PredicateAlgebra
lake env leanchecker Hstar.Oracle.HornCalculus
lake env leanchecker Hstar.Oracle.AckermannDerivation
lake test
```
