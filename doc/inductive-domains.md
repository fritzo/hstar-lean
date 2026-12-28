# Inductively generated domains and restricted recursion in `Completion`

Four checked Lean 4 modules unify `inductiveSup` accessible domains,
`RestrictedRecursion`, structural code induction, and Feferman-style
relativized inductive generation `IG(D, r)` with dependent sums `DJOIN`
inside `Hstar.Observation.Completion`. All theorems are sorry-free under
Lean's standard axioms.

## Overview and modules

Each layer builds directly on `Testable`, `inductiveSup`, and `Restricted.fix`
without duplicating existing oracle machinery:

| Module | Main definitions and theorems |
| --- | --- |
| [`Hstar/Oracle/DomainGuard.lean`](../Hstar/Oracle/DomainGuard.lean) | `DiscreteTestable`, `Classifies`, `guardOp` ($H_d$), `enumGuard`, `guardedGraph` / `graphToGuard`, idempotence (`guard_idem`), commutativity (`guard_comp_comm`), `S`-intersection (`guard_comp_eq_and`), `enumGuard_acceleration`, `enumGuard_simulation`, `cycle_union_counterexample`, `NoGo.no_semi_wf`, `NoGo.no_semi_nwf`, `NoGo.no_bool_wf`, `NoGo.no_bool_nwf`. |
| [`Hstar/Oracle/RestrictedDomain.lean`](../Hstar/Oracle/RestrictedDomain.lean) | `guard_Y_le`, `filterRel`, `guard_op_eq`, `wellFounded_guard_edge`, `guard_fix_le`, `le_guard_fix`, `le_guard_fix_raw`, `guard_fix_unique`, `guard_compare_via_fix`, `natGuard_induct_from_wfix`, `observer_commute_table`, `guard_fix_fusion_eq`, `acc_transGen_iff`, `pullbackRel`, `sumRel`, `prodRel`, `lexRel`, `ackFix_total`, `ackFix_unique`. |
| [`Hstar/Oracle/CodeInduction.lean`](../Hstar/Oracle/CodeInduction.lean) | `codeBase`, `codeGuard`, `SubtermCode`, `wf_subtermCode`, `subtermFilter`, `codeGuard_fix_le`, `le_codeGuard_fix`, `paraMap`, `op_paraStep_eq_comp_paraMap`, `le_paraCode_fix`, `paraCode_fix_le`, `codeGuard_para_induct`, `codeGuard_struct_induct`. |
| [`Hstar/Oracle/ExplicitMath.lean`](../Hstar/Oracle/ExplicitMath.lean) | `AccIn`, `boxMask`, `bindC`, `transOfRel`, `igEnum`, `igClass`, `classifies_igClass`, `igClass_le`, `igClass_closed`, `igClass_induct`, `igClass_fix_unique`, `classifies_igClass_iter`, `djoin`, `djoinOn`, `familyOf`, `classifies_djoin_ig`, `classifies_ig_of_djoin_ig`, `brouwerIG`, `brouwerIG_verdicts`. |

## Comparing representations of $H_f$

The semiboolean-gated function guard `guardOp cast d a x = d x (a (cast x))`
yields the cleanest endomorphism algebra, while the guarded graph projection
is order-equivalent via an exact retraction.

1. **Function guard (`guardOp` / `enumGuard`):** For any classification `d`
   satisfying `Classifies T P d` (`BOT` on partial inputs, `TOP` on invalid
   inputs, `I` or `BOT` on canonical values), `H_d := guardOp T.cast d` is an
   endomorphism on completed functions satisfying:
   - `H_d a <= H_d b <-> forall x, P x -> a (encode x) <= b (encode x)`
     (`Classifies.guard_le_iff`).
   - Idempotence `H_d o H_d = H_d` (`Classifies.guard_idem`) and commutativity
     `H_{d1} o H_{d2} = H_{S d1 d2} = H_{d2} o H_{d1}`
     (`Classifies.guard_comp_eq_and`, `Classifies.guard_comp_comm`).
   - Avoiding `TOP` on valid inputs is required for commutativity:
     `guard_noncomm_with_top` exhibits `BOT (TOP x) != TOP (BOT x)`.
   - Full `nat.testOn` recovers `NatGuard.natGuard` on the nose
     (`guardOp_nat_testOn_eq_natGuard`).
2. **Boxed graph projection (`guardedGraph`):** Filtering out partial boxes via
   `T.testOn` gives `guardedGraph T (domStates T P) a = sup_{P x} PAIR x (a x)`,
   which retracts exactly onto `enumGuard` via `graphToGuard`
   (`graphToGuard_guardedGraph`, `guardedGraph_le_iff`). Unguarded
   `A (S PAIR a)` fails when `P` is empty because `domPartials` retains
   `box BOT` (`unguarded_graph_partials_counterexample`). Because `guardedGraph`
   maps functions to graphs rather than functions, it does not compose as an
   endomorphism.
3. **Sensitivity masking (`Restricted.Edge`):** Moving `H_d` into the step
   `op (filterRel T rel) (H_d s)` (`guard_op_eq`) makes every input outside `P`
   insensitive (`BOT` or `TOP`), turning a partially well-founded relation `R`
   into a globally well-founded `Edge` on all of `Behavior`
   (`wellFounded_guard_edge`).

## Cycle obstruction and intersection laws

Intersection lives cleanly on classifications (`S d1 d2`) and independent
product relations (`prodRel`), whereas joining prerequisite operators
(`f1 | f2`) can introduce cycles.

- **Obstruction (`cycle_union_counterexample`):** On `0 <1 1` and `1 <2 0`,
  both `f1` and `f2` are additive and globally well-founded, yet
  `inductiveSup Set.univ (f1 | f2) < inductiveSup Set.univ f1 ⊓ inductiveSup Set.univ f2`
  and `H_{f1 | f2} < H_{f1} o H_{f2}`.
- **Positive laws:** On domain classifications, `H_{d1} o H_{d2} = H_{S d1 d2}`
  is realized by the pure `S` combinator. On relations, `prodRel R1 R2` on
  `T1.prod T2` satisfies `Acc (prodRel R1 R2) (a, b) <-> Acc R1 a /\ Acc R2 b`
  (`acc_prodRel_iff`) with no cross-cycles; pulling back along the diagonal
  recovers `Acc R1 a /\ Acc R2 a`.
- **Acceleration and transport:** `enumGuard_acceleration` lifts
  `Additive.acceleration` directly to `H_{f o V f} = H_f`, and
  `enumGuard_simulation` transports `H_g` inequalities along any additive
  box-preserving simulation `g o h <= h o (f o V f)`.

## Localized `WFIX`, fusion, `CODE`, and Ackermann

Every localized comparison rule factors through `fix (filterRel T rel) (H_d s)`
using at most 3 variables per Horn clause.

| Rule | Statement (fixed `r = filterRel T rel`, `H = H_d`) | Variables | Lean theorem |
| --- | --- | --- | --- |
| Localized Park | `h o F <= h o F o h` and `h (F (h b)) <= h b -> h (Y F) <= h b` | 3 (`h, F, b`) | `guard_Y_le` |
| Lower `WFIX` | `H (op r s (H b)) <= H b -> fix r (H s) <= H b` | 2 (`s, b`) | `guard_fix_le` |
| Upper `WFIX` | `H a <= H (op r s (H a)) -> H a <= fix r (H s)` | 2 (`s, a`) | `le_guard_fix` |
| Raw upper `WFIX` | `H a <= H (op r s a) -> H a <= fix r (H s)` (downward-closed `P`) | 2 (`s, a`) | `le_guard_fix_raw` |
| Fusion | `h BOT = BOT`, `h TOP = TOP`, `h o s <= s' o (h o _)` -> `H (h o fix r (H s)) <= fix r (H s')` | 3 (`h, s, s'`) | `guard_fix_fusion_le` |
| `PARA_CODE` upper | `G a <= G (s o paraMap a) -> G a <= fix subterm (G (paraStep s))` | 2 (`a, s`) | `le_paraCode_fix` |
| `PARA_CODE` lower | `G (s o paraMap b) <= G b -> fix subterm (G (paraStep s)) <= G b` | 2 (`b, s`) | `paraCode_fix_le` |

- **`NatGuard` recovery:** `natGuard_induct_from_wfix` derives
  `NatGuard.natGuard_induct` as a corollary factored through
  `fix (filterRel nat natPredRel) (natGuard (natParaStep (a K) s))`.
- **`WFIX SUBTERM_CODE` vs. `PARA_CODE`:** Both rules are verified on the
  5-constructor hybrid code `CompletedHybridCodes.codeShape`. `WFIX subtermFilter`
  supports arbitrary well-founded subterm recursion (including transitive
  subterms via `V`), whereas `PARA_CODE` (`s o paraMap f`) specializes
  `op subtermFilter (paraStep s)` (`op_paraStep_eq_comp_paraMap`) to a 2-variable
  functorial step without `table` abstraction or `eqCode` dispatch, lowering
  E-graph term width for structural folds and paramorphisms.
- **Ackermann benchmark:** Instantiating `lexRel` (`representsRel_lex`,
  `wf_lexRel`) on `Nat x Nat` proves totality (`ackFix_total`) and uniqueness
  (`ackFix_unique`) of the pure SKJ Ackermann implementation `ackFix`.

## Relativized `IG(D, r)`, `DJOIN`, and Explicit Mathematics

Relativized inductive generation `igClass T d trans` and dependent sum
`djoinOn T1 T2 d e` close `Classifies` under arbitrary iteration and nesting,
interpreting the `EM_0 + J + IG` classification core inside `Completion`.

- **Formation and iteration:** `igClass T d trans = S d (classifyEnum T (inductiveSup Set.univ (comp (boxMask T.cast d) (bindC trans))))`
  classifies `AccIn P R` (`classifies_igClass`), satisfies inclusion
  `igClass T d trans <= d` (`igClass_le`), closure (`igClass_closed`),
  classification induction (`igClass_induct`), and localized `WFIX` elimination
  (`igClass_fix_unique`). Because `igClass` preserves `Classifies`, it iterates
  directly (`classifies_igClass_iter`).
- **Dependent sums and nesting:** `djoin d e p = d (p K) (e (p K) (p F))`
  realizes exact `SEMI` pair membership (`djoin_pair_eq_id_iff`), and
  `djoinOn T1 T2 d e` classifies `Sigma_{a in P} Q a` without requiring
  `e (encode a)` to behave well outside `P` (`classifies_djoinOn`). Using
  `familyOf` to internalize arbitrary families `a |-> igClass T2 (E a) (trans a)`
  into `Completion`, `classifies_djoin_ig` and `classifies_ig_of_djoin_ig` form
  `Sigma_{x in D} IG(E_x, r_x)` and outer `IG` over it.
- **Infinitely branching trees:** `brouwerIG` instantiates `igClass` on
  `brouwerRel`, where the limit ordinal `omega` (`num 2`) has infinitely many
  distinct accessible predecessors `{finOrd k | k : Nat}` while `num 4` loops;
  `brouwerIG_verdicts` certifies `brouwerIG (num 2) = I` and `brouwerIG (num 4) = BOT`.
- **Uniform combinators vs. external operations:** By the four no-go theorems
  (`NoGo.no_semi_wf`, `NoGo.no_semi_nwf`, `NoGo.no_bool_wf`, `NoGo.no_bool_nwf`),
  no element of `Completion` separates well-founded from ill-founded extensional
  relations in either polarity or encoding. Hence `guardOp`, `S`, `J`, `djoin`,
  `boxMask`, `classifyEnum`, `V`, `filterRel`, and `Restricted.fix` are pure
  SKJ combinators, whereas `inductiveSup` / `igClass` (and hence iterated `IG`
  beyond the stratified `Pi^1_1 / Delta^1_1` ceiling of `SKJ[OLESS]`) are
  external semantic operations exposed via Horn rules.

## Review

```sh
lake build Hstar.Oracle.DomainGuard Hstar.Oracle.RestrictedDomain Hstar.Oracle.CodeInduction Hstar.Oracle.ExplicitMath
lake env leanchecker Hstar.Oracle.DomainGuard
lake env leanchecker Hstar.Oracle.RestrictedDomain
lake env leanchecker Hstar.Oracle.CodeInduction
lake env leanchecker Hstar.Oracle.ExplicitMath
lake test
```
