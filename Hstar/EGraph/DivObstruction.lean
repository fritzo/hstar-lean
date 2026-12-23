module

public import Hstar.EGraph.HorizonSpeedup
public import Hstar.Div
public import Hstar.ConvergenceUndecidable
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce

/-!
# The `DIV(x)` halting-memorization lever and exponential shell separation

Formalizes Target 2 (Goals A and B) from `doc/enumeration-speedup.md`:

1. **Goal A — Unconditional exponential separation on `DIV`-wrapped shells
   (`div_shell_exp_separation`, `div_shell_linear_complexity_separation`):**
   For *any* sound congruence-closed finite E-graph `G : FiniteEGraph m` (with
   no saturation or max-rule-weight assumption), let `d` be a
   `KBStep kSchematic G`-normal form of `Term.div`. Every behavior `c` in
   `cumClassFinset d_N` outside `Set.range G.interp` yields a distinct
   `KBStep kSchematic G`-irreducible normal form `.app d x` of leaf count
   `≤ d_N + Term.div.leafCount`, while `Behavior.div_range` collapses all of
   them to at most `2` semantic equivalence classes (`BOT` and `TOP`).
   At linear complexity `C = A * N + B + Term.div.leafCount = Θ(N)`, any
   `G` with `m ≤ 2^N` classes leaves at least `2^N` pairwise-distinct
   `DIV`-wrapped normal forms representing at most `2` semantic behaviors.
2. **Goal B — Halting-memorization obstruction
   (`no_re_div_collapse_finite`, `infinite_eqv_classes_div_bot`,
   `no_computable_div_decider`):**
   Using `PartrecCompiler` and `ComputablePred.halting_problem_not_re`, no
   sound recursively enumerable rewrite/Horn equivalence relation can collapse
   divergent `DIV x` terms into finitely many equivalence classes (even though
   all of them denote `BOT`), and no computable sound system can decide
   `DIV x = TOP` versus `DIV x = BOT`.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)
open Hstar.Diffusion
open Hstar.PartrecCompiler
open Filter Topology
open scoped BigOperators

/-! ### 1. Basic `KBStep` normal-form and unrepresented-term lemmas -/

theorem KBStep.leafCount_le {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBStep R G t u) : u.leafCount ≤ t.leafCount := by
  rw [← termWeight_eq_leafCount, ← termWeight_eq_leafCount]
  exact termWeight_le_of_termLt h.termLt

theorem KBSteps.leafCount_le {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {t u : Term}
    (h : KBSteps R G t u) : u.leafCount ≤ t.leafCount := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact hs.leafCount_le.trans ih

/-- Every term reduces under `KBSteps R G` to a `KBStep R G`-irreducible normal
form with equal denotation and non-increasing leaf count. -/
theorem exists_kbIrred_of_term (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) (t : Term) :
    ∃ u : Term, KBSteps R G t u ∧ KBIrreducible R G u ∧
      denoteTerm u = denoteTerm t ∧ u.leafCount ≤ t.leafCount := by
  obtain ⟨u, hsteps, hnf⟩ := exists_nf_of_wf (kb_terminates R G) t
  exact ⟨u, hsteps, hnf, (KBSteps.sound hsteps).symm, KBSteps.leafCount_le hsteps⟩

/-- The schematic interface also permits semantic equality as an oracle.
Every strict decrease within a behavior is a step. -/
def semanticSchematic : SchematicSystem where
  step t u := termLt u t ∧ denoteTerm t = denoteTerm u
  sound h := h.2
  decreasing h := h.1
  appL h := ⟨termLt_app_mono_left h.1 _, congrArg (fun f => Behavior.app f _) h.2⟩
  appR h := ⟨termLt_app_mono_right _ h.1, congrArg (Behavior.app _) h.2⟩

/-- Soundness and decrease alone allow perfect deduplication, so a universal
strict gap for the schematic interface requires an effectiveness hypothesis. -/
theorem kbBall_semanticSchematic_card {m : ℕ} (G : FiniteEGraph m) (n : ℕ) :
    (kbBall semanticSchematic G n).card = cumClassCount n := by
  let f (t : Term) : RepresentedBehavior := ⟨denoteTerm t, ⟨t, rfl⟩⟩
  unfold cumClassCount
  refine Finset.card_bij (fun t _ => f t) (fun t ht => ?_) (fun t ht u hu he => ?_)
    (fun c hc => ?_)
  · exact mem_cumClassFinset_iff.mpr ((minLeafCount_le (t := t) rfl).trans (mem_kbBall_iff.mp ht).1)
  · have hden : denoteTerm t = denoteTerm u := congrArg Subtype.val he
    rcases termLt_total t u with hlt | h | hgt
    · exact ((mem_kbBall_iff.mp hu).2 _ (KBStep.of_R ⟨hlt, hden.symm⟩)).elim
    · exact h
    · exact ((mem_kbBall_iff.mp ht).2 _ (KBStep.of_R ⟨hgt, hden⟩)).elim
  · obtain ⟨t, ht, hlen⟩ := exists_minLeafCount_rep c.2
    obtain ⟨u, _, hirr, hden, hle⟩ := exists_kbIrred_of_term semanticSchematic G t
    refine ⟨u, mem_kbBall_iff.mpr ⟨hle.trans (hlen.le.trans (mem_cumClassFinset_iff.mp hc)), hirr⟩,
      Subtype.ext (hden.trans ht)⟩

theorem not_represents_of_not_mem_range {m : Nat} {G : FiniteEGraph m} {t : Term}
    (h : denoteTerm t ∉ Set.range G.interp) : ∀ c : Fin m, ¬ Represents G t c := by
  intro c hc
  exact h ⟨c, hc.sound.symm⟩

theorem distillLookup_eq_none_of_not_represented_right {m : Nat} {G : FiniteEGraph m} {f x : Term}
    (hx : ∀ c : Fin m, ¬ Represents G x c) : distillLookup G f x = none := by
  cases h : distillLookup G f x with
  | none => rfl
  | some r =>
    obtain ⟨_, b, _, _, _, hb, _, _⟩ :=
      (mem_distillRules_iff G).mp ((distillLookup_eq_some_iff G).mp h)
    exact (hx b (extractMin_represents G hb)).elim

theorem distillLookup_eq_none_of_not_represented_left {m : Nat} {G : FiniteEGraph m} {f x : Term}
    (hf : ∀ c : Fin m, ¬ Represents G f c) : distillLookup G f x = none := by
  cases h : distillLookup G f x with
  | none => rfl
  | some r =>
    obtain ⟨a, _, _, _, ha, _, _, _⟩ :=
      (mem_distillRules_iff G).mp ((distillLookup_eq_some_iff G).mp h)
    exact (hf a (extractMin_represents G ha)).elim

/-- No sound representative of `Behavior.div` has the shape `.app .k a`. -/
theorem isKApp_eq_false_of_denote_div {d : Term}
    (hd : denoteTerm d = Behavior.div) : isKApp d = false := by
  cases d with
  | s | k | j => rfl
  | app f a =>
    cases f with
    | s | j | app _ _ => rfl
    | k =>
      have hbot : Behavior.app (denoteTerm (.app .k a)) ⊥ = denoteTerm a :=
        CombinatoryAlgebra.app_k (denoteTerm a) ⊥
      have htop : Behavior.app (denoteTerm (.app .k a)) Top.top = denoteTerm a :=
        CombinatoryAlgebra.app_k (denoteTerm a) Top.top
      rw [hd, Behavior.div_bot] at hbot
      rw [hd, Behavior.div_top] at htop
      exact (Behavior.bot_ne_top (hbot.trans htop.symm)).elim

/-- Every finite sound E-graph `G` admits a `KBStep kSchematic G`-irreducible
representative `d` of `Behavior.div` with `d.leafCount ≤ Term.div.leafCount`
and `isKApp d = false`. -/
theorem exists_kbIrred_div {m : Nat} (G : FiniteEGraph m) :
    ∃ d : Term,
      KBIrreducible kSchematic G d ∧
      denoteTerm d = Behavior.div ∧
      d.leafCount ≤ Term.div.leafCount ∧
      isKApp d = false := by
  obtain ⟨d, _, hirr, hden, hleaf⟩ := exists_kbIrred_of_term kSchematic G Term.div
  have hdiv : denoteTerm d = Behavior.div := hden
  exact ⟨d, hirr, hdiv, hleaf, isKApp_eq_false_of_denote_div hdiv⟩

/-- Applying a `KBStep kSchematic G`-irreducible `DIV` representative `d` to an
unrepresented `KBStep kSchematic G`-irreducible term `x` produces a
`KBStep kSchematic G`-irreducible term. -/
theorem kbIrreducible_app_div_of_not_represented {m : Nat} {G : FiniteEGraph m} {d x : Term}
    (hd_irr : KBIrreducible kSchematic G d) (hd_nonk : isKApp d = false)
    (hx_irr : KBIrreducible kSchematic G x) (hx_unrep : ∀ c : Fin m, ¬ Represents G x c) :
    KBIrreducible kSchematic G (.app d x) := by
  intro u hu
  rcases hu with hr | hdist
  · cases hr with
    | root _ _ => simp [isKApp] at hd_nonk
    | appL hrf => exact hd_irr _ (Or.inl hrf)
    | appR hrx => exact hx_irr _ (Or.inl hrx)
  · cases hdist with
    | root hl =>
      rw [distillLookup_eq_none_of_not_represented_right hx_unrep] at hl
      cases hl
    | appL hdf => exact hd_irr _ (Or.inr hdf)
    | appR hdx => exact hx_irr _ (Or.inr hdx)

/-! ### 2. Goal A: Exponential separation on `DIV`-wrapped shells -/

/-- **Unconditional `DIV`-shell separation (Target 2A):**
For *any* sound congruence-closed finite E-graph `G : FiniteEGraph m` and any
leaf-count horizon `d_N`, there is a `KBStep kSchematic G`-normal form `d` of
`Term.div` and a finset `S ⊆ kbBall kSchematic G (d_N + Term.div.leafCount)` of
`DIV`-wrapped normal forms such that:
1. `cumClassCount d_N - m ≤ S.card`,
2. every `t ∈ S` denotes either `BOT` or `TOP`, and
3. `(S.image denoteTerm).card ≤ 2`. -/
theorem div_shell_exp_separation {m : Nat} (G : FiniteEGraph m) (d_N : ℕ) :
    ∃ (d : Term) (S : Finset Term),
      denoteTerm d = Behavior.div ∧
      S ⊆ kbBall kSchematic G (d_N + Term.div.leafCount) ∧
      (∀ t ∈ S, ∃ x : Term, t = .app d x ∧ (denoteTerm t = ⊥ ∨ denoteTerm t = Top.top)) ∧
      cumClassCount d_N - m ≤ S.card ∧
      (haveI := Classical.decEq Behavior; (S.image denoteTerm).card ≤ 2) := by
  classical
  obtain ⟨d, hd_irr, hd_den, hd_leaf, hd_nonk⟩ := exists_kbIrred_div G
  let covered : Finset RepresentedBehavior :=
    (cumClassFinset d_N).filter fun c => c.1 ∈ Set.range G.interp
  let uncovered : Finset RepresentedBehavior :=
    (cumClassFinset d_N).filter fun c => c.1 ∉ Set.range G.interp
  have hcov_card : covered.card ≤ m := by
    let g : {c // c ∈ covered} → Fin m := fun x =>
      Classical.choose (Finset.mem_filter.mp x.2).2
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hx : G.interp (g x) = x.1.1 := Classical.choose_spec (Finset.mem_filter.mp x.2).2
      have hy : G.interp (g y) = y.1.1 := Classical.choose_spec (Finset.mem_filter.mp y.2).2
      apply Subtype.ext
      apply Subtype.ext
      rw [← hx, ← hy, hxy]
    calc
      covered.card = covered.attach.card := covered.card_attach.symm
      _ = (covered.attach.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by simp
  have hpart : cumClassCount d_N = covered.card + uncovered.card := by
    have hunion : cumClassFinset d_N = covered ∪ uncovered := by
      ext c
      simp only [covered, uncovered, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint covered uncovered := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    change (cumClassFinset d_N).card = covered.card + uncovered.card
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have huncov_card : cumClassCount d_N - m ≤ uncovered.card := by omega
  have hrep_un : ∀ c : RepresentedBehavior,
      ∃ x : Term, KBIrreducible kSchematic G x ∧ denoteTerm x = c.1 ∧
        x.leafCount ≤ minLeafCount c.1 := by
    intro c
    obtain ⟨t, ht_den, ht_leaf⟩ := exists_minLeafCount_rep c.2
    obtain ⟨x, _, hx_irr, hx_den, hx_leaf⟩ := exists_kbIrred_of_term kSchematic G t
    exact ⟨x, hx_irr, hx_den.trans ht_den, hx_leaf.trans ht_leaf.le⟩
  let pick : RepresentedBehavior → Term := fun c => Classical.choose (hrep_un c)
  let S : Finset Term := uncovered.image fun c => Term.app d (pick c)
  have hpick_inj : Set.InjOn (fun c => Term.app d (pick c)) (uncovered : Set RepresentedBehavior) := by
    intro c₁ _ c₂ _ heq
    simp only [Term.app.injEq, true_and] at heq
    have h1 : denoteTerm (pick c₁) = c₁.1 := (Classical.choose_spec (hrep_un c₁)).2.1
    have h2 : denoteTerm (pick c₂) = c₂.1 := (Classical.choose_spec (hrep_un c₂)).2.1
    apply Subtype.ext
    rw [← h1, ← h2, heq]
  have hS_card : S.card = uncovered.card := Finset.card_image_of_injOn hpick_inj
  refine ⟨d, S, hd_den, ?_, ?_, by omega, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩
    have hc_mem := (Finset.mem_filter.mp hc).1
    have hc_not := (Finset.mem_filter.mp hc).2
    have hspec := Classical.choose_spec (hrep_un c)
    have hleaf_c : minLeafCount c.1 ≤ d_N := mem_cumClassFinset_iff.mp hc_mem
    have hpick_leaf : (pick c).leafCount ≤ minLeafCount c.1 := hspec.2.2
    rw [mem_kbBall_iff]
    refine ⟨?_, ?_⟩
    · simp only [Term.leafCount_app]
      omega
    · refine kbIrreducible_app_div_of_not_represented hd_irr hd_nonk hspec.1 ?_
      apply not_represents_of_not_mem_range
      rw [hspec.2.1]
      exact hc_not
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨c, _, rfl⟩
    refine ⟨pick c, rfl, ?_⟩
    change Behavior.app (denoteTerm d) (denoteTerm (pick c)) = ⊥ ∨
      Behavior.app (denoteTerm d) (denoteTerm (pick c)) = Top.top
    rw [hd_den]
    exact Behavior.div_range _
  · have hsub2 : S.image denoteTerm ⊆ ({⊥, Top.top} : Finset Behavior) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨c, _, rfl⟩
      have hrange : Behavior.app Behavior.div (denoteTerm (pick c)) = ⊥ ∨
          Behavior.app Behavior.div (denoteTerm (pick c)) = Top.top := Behavior.div_range _
      change Behavior.app (denoteTerm d) (denoteTerm (pick c)) ∈ ({⊥, Top.top} : Finset Behavior)
      rw [hd_den]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hrange
    exact (Finset.card_le_card hsub2).trans (by
      exact (Finset.card_insert_le _ _).trans (by simp))

/-- **Linear-complexity `Ω(2^N)` separation on `DIV`-wrapped shells:**
There exist fixed constants `A ≥ 1` and `B` (independent of `N` and `G`) such
that for every `N : ℕ` and every sound congruence-closed `G : FiniteEGraph m`
with `m ≤ 2^N` classes, at linear complexity `C = A * N + B + Term.div.leafCount`,
`KBStep kSchematic G` leaves at least `2^N` pairwise-distinct `DIV`-wrapped
normal forms representing at most `2` semantic equivalence classes. -/
theorem div_shell_linear_complexity_separation :
    ∃ A B : ℕ, 1 ≤ A ∧
      ∀ (N m : ℕ) (G : FiniteEGraph m), m ≤ 2 ^ N →
        ∃ (d : Term) (S : Finset Term),
          denoteTerm d = Behavior.div ∧
          S ⊆ kbBall kSchematic G (A * N + B + Term.div.leafCount) ∧
          2 ^ N ≤ S.card ∧
          (haveI := Classical.decEq Behavior; (S.image denoteTerm).card ≤ 2) := by
  have hβ_pos : 0 < betaCritHstar := betaCritHstar_pos
  let β₀ : ℝ := betaCritHstar / 2
  have hβ₀_pos : 0 < β₀ := half_pos hβ_pos
  have hev : ∀ᶠ n : ℕ in atTop,
      β₀ < Real.log (cumClassCount n : ℝ) / (n : ℝ) :=
    tendsto_log_cumClassCount_div.eventually (lt_mem_nhds (by dsimp only [β₀]; linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  obtain ⟨A₀, hA₀⟩ := exists_nat_gt (Real.log 2 / β₀)
  let A : ℕ := max A₀ 1
  have hA_pos : 1 ≤ A := le_max_right A₀ 1
  have hA_log : Real.log 2 ≤ β₀ * (A : ℝ) := by
    have h1 : Real.log 2 / β₀ < (A : ℝ) := lt_of_lt_of_le hA₀ (by exact_mod_cast le_max_left A₀ 1)
    exact ((div_lt_iff₀ hβ₀_pos).mp h1).le.trans_eq (mul_comm _ _)
  let B : ℕ := max (max N₁ 1) A
  have hB_ge_N₁ : N₁ ≤ B := le_trans (le_max_left N₁ 1) (le_max_left _ A)
  have hB_ge_1 : 1 ≤ B := le_trans (le_max_right N₁ 1) (le_max_left _ A)
  have hB_ge_A : A ≤ B := le_max_right _ A
  refine ⟨A, B, hA_pos, fun N m G hm => ?_⟩
  let d_N : ℕ := A * N + B
  have hd_ge_N₁ : N₁ ≤ d_N := by omega
  have hd_ge_1 : 1 ≤ d_N := by omega
  have hlog_gt : β₀ < Real.log (cumClassCount d_N : ℝ) / (d_N : ℝ) := hN₁ d_N hd_ge_N₁
  have hd_pos : (0 : ℝ) < (d_N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_mul : β₀ * (d_N : ℝ) < Real.log (cumClassCount d_N : ℝ) :=
    (lt_div_iff₀ hd_pos).mp hlog_gt
  have hQ_pos : (0 : ℝ) < (cumClassCount d_N : ℝ) :=
    Nat.cast_pos.mpr (cumClassCount_pos hd_ge_1)
  have hQ_ge_exp : Real.exp (β₀ * (d_N : ℝ)) ≤ (cumClassCount d_N : ℝ) :=
    (Real.exp_le_exp.mpr hlog_mul.le).trans_eq (Real.exp_log hQ_pos)
  have hexp_ge : ((2 * 2 ^ N : ℕ) : ℝ) ≤ Real.exp (β₀ * (d_N : ℝ)) := by
    have hpow2 : ((2 ^ (N + 1) : ℕ) : ℝ) = Real.exp (((N + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_cast
    have h2eq : ((2 * 2 ^ N : ℕ) : ℝ) = ((2 ^ (N + 1) : ℕ) : ℝ) := by
      rw [pow_succ']
    rw [h2eq, hpow2]
    refine Real.exp_le_exp.mpr ?_
    have hB_log : Real.log 2 ≤ β₀ * (B : ℝ) :=
      hA_log.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hB_ge_A) hβ₀_pos.le)
    calc
      ((N + 1 : ℕ) : ℝ) * Real.log 2 = (N : ℝ) * Real.log 2 + Real.log 2 := by push_cast; ring
      _ ≤ (N : ℝ) * (β₀ * (A : ℝ)) + β₀ * (B : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hA_log (Nat.cast_nonneg N)) hB_log
      _ = β₀ * ((A * N + B : ℕ) : ℝ) := by push_cast; ring
  have hQ_ge_nat : 2 * 2 ^ N ≤ cumClassCount d_N := by
    exact_mod_cast hexp_ge.trans hQ_ge_exp
  obtain ⟨d, S, hd_den, hS_sub, _, hS_card, hS_sem⟩ := div_shell_exp_separation G d_N
  exact ⟨d, S, hd_den, hS_sub, by omega, hS_sem⟩

/-! ### 3. Goal B: Halting-memorization obstruction -/

/-- Bridging `PartrecCompiler.haltTerm` and `Term.div`: `DIV (haltTerm U c)`
denotes `TOP` iff `c` halts on `0`, and `BOT` iff `c` diverges on `0`. -/
theorem denoteTerm_div_haltTerm_top_iff {U : Term}
    (hU : ∀ c : Nat.Partrec.Code,
      Behavior.app (Algebra.denote U) (num (Encodable.encode c)) = natCode.val (c.eval 0))
    (c : Nat.Partrec.Code) :
    denoteTerm (.app .div (haltTerm U c)) = Top.top ↔ (c.eval 0).Dom := by
  rw [← haltTerm_converges U hU c]
  constructor
  · intro h
    by_contra hnc
    have hbot : denoteTerm (.app .div (haltTerm U c)) = ⊥ := by
      have heq := Observation.Behavior.sound (Observation.div_equiv_bot hnc)
      change Behavior.ofCode (.divApply (.ofTerm (haltTerm U c))) = ⊥ at heq
      simpa only [denoteTerm, Observation.Behavior.denote_eq, Observation.Code.divApply,
        Observation.Code.ofTerm] using heq
    exact Behavior.bot_ne_top (hbot.symm.trans h)
  · intro hc
    have heq := Observation.Behavior.sound (Observation.div_equiv_top hc)
    change Behavior.ofCode (.divApply (.ofTerm (haltTerm U c))) = Top.top at heq
    simpa only [denoteTerm, Observation.Behavior.denote_eq, Observation.Code.divApply,
      Observation.Code.ofTerm] using heq

theorem denoteTerm_div_haltTerm_bot_iff {U : Term}
    (hU : ∀ c : Nat.Partrec.Code,
      Behavior.app (Algebra.denote U) (num (Encodable.encode c)) = natCode.val (c.eval 0))
    (c : Nat.Partrec.Code) :
    denoteTerm (.app .div (haltTerm U c)) = ⊥ ↔ ¬ (c.eval 0).Dom := by
  rw [← haltTerm_converges U hU c]
  constructor
  · intro h hc
    have htop : denoteTerm (.app .div (haltTerm U c)) = Top.top := by
      have heq := Observation.Behavior.sound (Observation.div_equiv_top hc)
      change Behavior.ofCode (.divApply (.ofTerm (haltTerm U c))) = Top.top at heq
      simpa only [denoteTerm, Observation.Behavior.denote_eq, Observation.Code.divApply,
        Observation.Code.ofTerm] using heq
    exact Behavior.bot_ne_top (h.symm.trans htop)
  · intro hnc
    have heq := Observation.Behavior.sound (Observation.div_equiv_bot hnc)
    change Behavior.ofCode (.divApply (.ofTerm (haltTerm U c))) = ⊥ at heq
    simpa only [denoteTerm, Observation.Behavior.denote_eq, Observation.Code.divApply,
      Observation.Code.ofTerm] using heq

private theorem rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∨ q a) := by
  obtain ⟨k, hk, hmem⟩ := Partrec.merge hp hq (fun _ _ _ _ _ => rfl)
  exact hk.dom_re.of_eq fun a => by
    simp only [Part.dom_iff_mem, hmem, Part.mem_assert_iff, Part.mem_some_iff]
    constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> [exact Or.inl h; exact Or.inr h]
    · rintro (h | h) <;> [exact ⟨(), Or.inl ⟨h, trivial⟩⟩; exact ⟨(), Or.inr ⟨h, trivial⟩⟩]

private theorem rePred_false {α : Type*} [Primcodable α] : REPred (fun _ : α => False) := by
  have hc : ComputablePred (fun _ : α => False) :=
    ⟨inferInstance, (Computable.const false).of_eq fun _ => rfl⟩
  exact hc.to_re

private theorem rePred_mem_finset {α : Type*} [Primcodable α] (F : Finset α) :
    REPred (fun x : α => x ∈ F) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact rePred_false.of_eq fun _ => by simp
  | insert a s _ ih =>
    have hsing : REPred (fun x : α => x = a) := by
      obtain ⟨d, hd⟩ := Primrec.eq (α := α)
      have hc : ComputablePred (fun x : α => x = a) :=
        ⟨fun x => d (x, a), hd.to_comp.comp (Computable.id.pair (Computable.const a))⟩
      exact hc.to_re
    exact (rePred_or hsing ih).of_eq fun x => by simp [Finset.mem_insert]

private theorem rePred_finset_exists {α β : Type*} [Primcodable α]
    (M : Finset β) (P : β → α → Prop) (hP : ∀ b ∈ M, REPred (P b)) :
    REPred (fun x : α => ∃ b ∈ M, P b x) := by
  classical
  induction M using Finset.induction_on with
  | empty => exact rePred_false.of_eq fun _ => by simp
  | insert a s _ ih =>
    have ha : REPred (P a) := hP a (Finset.mem_insert_self a s)
    have hs : REPred (fun x => ∃ b ∈ s, P b x) :=
      ih fun b hb => hP b (Finset.mem_insert_of_mem hb)
    exact (rePred_or ha hs).of_eq fun x => by simp

/-- **Halting-memorization obstruction (Target 2B):**
Let `Eqv : Term → Term → Prop` be *any* sound relation (`Eqv t u → denoteTerm t = denoteTerm u`)
whose encoded pairs form a recursively enumerable predicate. Then for *any*
finite set `M : Finset Term` of candidate normal forms (e.g., `{Term.bottom}`
or all canonical representatives of a finite E-graph), there are **infinitely
many** `c : Nat.Partrec.Code` such that `DIV (haltTerm U c)` denotes `BOT` yet
is NOT `Eqv`-related to any `m ∈ M`. -/
theorem no_re_div_collapse_finite (Eqv : Term → Term → Prop)
    (hsound : ∀ {t u : Term}, Eqv t u → denoteTerm t = denoteTerm u)
    (hre : REPred fun n : ℕ =>
      ∃ t u : Term, Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ Eqv t u) :
    ∃ U : Term,
      (∀ c : Nat.Partrec.Code,
        denoteTerm (.app .div (haltTerm U c)) = ⊥ ↔ ¬ (c.eval 0).Dom) ∧
      ∀ M : Finset Term,
        {c : Nat.Partrec.Code |
          denoteTerm (.app .div (haltTerm U c)) = ⊥ ∧
          ∀ m ∈ M, ¬ Eqv (.app .div (haltTerm U c)) m}.Infinite := by
  classical
  obtain ⟨U, hU⟩ := exists_universal
  refine ⟨U, fun c => denoteTerm_div_haltTerm_bot_iff hU c, fun M => ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F : Finset Nat.Partrec.Code := hfin.toFinset
  let Mbot : Finset Term := M.filter fun m => denoteTerm m = ⊥
  have hcomp_div : Computable fun c : Nat.Partrec.Code =>
      encodeTerm (.app .div (haltTerm U c)) := by
    have : Computable fun c : Nat.Partrec.Code =>
        Nat.pair (encodeTerm .div) (encodeTerm (haltTerm U c)) + 3 :=
      Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
        (Primrec₂.natPair.to_comp.comp (Computable.const _) (computable_haltTerm U))))
    exact this
  have hre_m : ∀ m ∈ Mbot, REPred fun c : Nat.Partrec.Code =>
      Eqv (.app .div (haltTerm U c)) m := by
    intro m _
    have hg : Computable fun c : Nat.Partrec.Code =>
        Nat.pair (encodeTerm (.app .div (haltTerm U c))) (encodeTerm m) :=
      Primrec₂.natPair.to_comp.comp hcomp_div (Computable.const _)
    have hcomp_re : REPred fun c : Nat.Partrec.Code =>
        ∃ t u : Term, Nat.pair (encodeTerm t) (encodeTerm u) =
          Nat.pair (encodeTerm (.app .div (haltTerm U c))) (encodeTerm m) ∧ Eqv t u :=
      Partrec.comp hre hg
    exact hcomp_re.of_eq fun c => by
      constructor
      · rintro ⟨t, u, he, htu⟩
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp he
        rw [encodeTerm_injective h1, encodeTerm_injective h2] at htu
        exact htu
      · exact fun h => ⟨_, _, rfl, h⟩
  have hre_union : REPred fun c : Nat.Partrec.Code =>
      (∃ m ∈ Mbot, Eqv (.app .div (haltTerm U c)) m) ∨ c ∈ F :=
    rePred_or (rePred_finset_exists Mbot _ hre_m) (rePred_mem_finset F)
  refine ComputablePred.halting_problem_not_re 0 (hre_union.of_eq fun c => ?_)
  constructor
  · rintro (⟨m, hm, heqv⟩ | hcF)
    · have hm_bot : denoteTerm m = ⊥ := (Finset.mem_filter.mp hm).2
      have hdiv_bot : denoteTerm (.app .div (haltTerm U c)) = ⊥ := (hsound heqv).trans hm_bot
      exact (denoteTerm_div_haltTerm_bot_iff hU c).mp hdiv_bot
    · have hc_set := hfin.mem_toFinset.mp hcF
      exact (denoteTerm_div_haltTerm_bot_iff hU c).mp hc_set.1
  · intro hndom
    have hdiv_bot : denoteTerm (.app .div (haltTerm U c)) = ⊥ :=
      (denoteTerm_div_haltTerm_bot_iff hU c).mpr hndom
    by_cases hhit : ∃ m ∈ M, Eqv (.app .div (haltTerm U c)) m
    · obtain ⟨m, hm, heqv⟩ := hhit
      have hm_bot : denoteTerm m = ⊥ := (hsound heqv).symm.trans hdiv_bot
      exact Or.inl ⟨m, Finset.mem_filter.mpr ⟨hm, hm_bot⟩, heqv⟩
    · push Not at hhit
      exact Or.inr (hfin.mem_toFinset.mpr ⟨hdiv_bot, hhit⟩)

/-- **Infinite quotient blowup on `DIV`-terms:** Every sound RE equivalence
relation `Eqv` splits the divergent `DIV`-terms (all semantically equal to
`BOT`) into infinitely many pairwise `Eqv`-inequivalent terms. -/
theorem infinite_eqv_classes_div_bot (Eqv : Term → Term → Prop)
    (hsound : ∀ {t u : Term}, Eqv t u → denoteTerm t = denoteTerm u)
    (hre : REPred fun n : ℕ =>
      ∃ t u : Term, Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ Eqv t u) :
    ∀ k : ℕ, ∃ xs : Fin k → Term,
      (∀ i, denoteTerm (.app .div (xs i)) = ⊥) ∧
      ∀ i j, i < j → ¬ Eqv (.app .div (xs j)) (.app .div (xs i)) := by
  obtain ⟨U, _, hinf⟩ := no_re_div_collapse_finite Eqv hsound hre
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨xs, hbot, hne⟩ := ih
    let M : Finset Term := Finset.univ.image fun i : Fin k => Term.app .div (xs i)
    obtain ⟨c, hc_bot, hc_miss⟩ := (hinf M).nonempty
    refine ⟨Fin.snoc xs (haltTerm U c), ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using hc_bot
      · intro j
        simpa only [Fin.snoc_castSucc] using hbot j
    · intro i j hij
      revert i hij
      refine Fin.lastCases ?_ ?_ j
      · intro i hij
        cases i using Fin.lastCases with
        | last => exact (lt_irrefl _ hij).elim
        | cast i' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hc_miss _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
      · intro j' i hij
        cases i using Fin.lastCases with
        | last =>
          have : ¬ (Fin.last k < j'.castSucc) := not_lt.mpr (Fin.le_last _)
          exact (this hij).elim
        | cast i' =>
          simp only [Fin.snoc_castSucc]
          exact hne i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Gate a payload with a computation returning a Scott numeral on success.
Both numeral branches select the same payload. -/
def gateTerm (t x : Term) : Term :=
  .app (.app (.app t .identity) (.app .k .identity)) x

theorem denote_gateTerm_bot {t : Term} (ht : denoteTerm t = ⊥) (x : Term) :
    denoteTerm (gateTerm t x) = ⊥ := by
  change Behavior.app (Behavior.app (Behavior.app (denoteTerm t) _) _) _ = _
  rw [ht, Behavior.bot_apply, Behavior.bot_apply, Behavior.bot_apply]

theorem denote_gateTerm_num {t : Term} {m : ℕ} (ht : denoteTerm t = num m) (x : Term) :
    denoteTerm (gateTerm t x) = denoteTerm x := by
  have hselect : Behavior.app (Behavior.app (denoteTerm t) (denoteTerm .identity))
      (Behavior.app (denoteTerm .k) (denoteTerm .identity)) = denoteTerm .identity := by
    rw [ht]
    cases m with
    | zero => exact Behavior.k_apply _ _
    | succ m => rw [num_succ_apply, Behavior.k_apply]
  change Behavior.app (Behavior.app (Behavior.app (denoteTerm t) (denoteTerm .identity))
    (Behavior.app (denoteTerm .k) (denoteTerm .identity))) (denoteTerm x) = _
  rw [hselect, Behavior.identity_apply]

private theorem primrec_encodeApp : Primrec₂ fun f x => Nat.pair f x + 3 :=
  Primrec.nat_add.comp₂ Primrec₂.natPair (Primrec.const _)

private theorem computable_encodeGate {α : Type} [Primcodable α] {t x : α → Term}
    (ht : Computable fun a => encodeTerm (t a)) (hx : Computable fun a => encodeTerm (x a)) :
    Computable fun a => encodeTerm (gateTerm (t a) (x a)) :=
  primrec_encodeApp.to_comp.comp
    (primrec_encodeApp.to_comp.comp (primrec_encodeApp.to_comp.comp ht (Computable.const _))
      (Computable.const _)) hx

private theorem computable_encodeBitTerm :
    Computable fun bs => encodeTerm (BitstringAntichain.bitTermRaw bs) := by
  let appCode (f x : ℕ) := Nat.pair f x + 3
  let step (b : Bool) (n : ℕ) :=
    bif b then appCode (appCode (encodeTerm .pair) n) (encodeTerm .bottom)
    else appCode (appCode (encodeTerm .pair) (encodeTerm .bottom)) n
  have hstep : Primrec₂ step := by
    apply Primrec.cond Primrec.fst
    · exact primrec_encodeApp.comp (primrec_encodeApp.comp (Primrec.const _) Primrec.snd)
        (Primrec.const _)
    · exact primrec_encodeApp.comp (Primrec.const _) Primrec.snd
  have hfold : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => step p.1 p.2) :=
    hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const (encodeTerm .top))
    hfold).to_comp.of_eq fun bs => ?_
  change bs.foldr step (encodeTerm .top) = _
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldr_cons, ih]
    cases b <;> rfl

set_option maxHeartbeats 800000 in
-- Elaboration of the encoded search composes several primitive recursive maps.
private theorem partrec_find_witness {α β : Type} [Denumerable α]
    [Primcodable β] [Inhabited β] {p : α × β → Prop} (hp : REPred p) :
    ∃ f : α →. β, Partrec f ∧
      (∀ a b, b ∈ f a → p (a, b)) ∧ (∀ a, (f a).Dom ↔ ∃ b, p (a, b)) := by
  let witness (n : ℕ) : β := (Encodable.decode n).getD default
  have hw : Computable witness := Computable.option_getD Computable.decode (Computable.const _)
  have hs : ∀ b, witness (Encodable.encode b) = b := by
    intro b
    simp [witness]
  let pred (n : ℕ) := p (Denumerable.ofNat α n.unpair.1, witness n.unpair.2)
  have hpred : REPred pred := hp.comp <|
    ((Computable.ofNat α).comp (Primrec.fst.comp Primrec.unpair).to_comp).pair
      (hw.comp (Primrec.snd.comp Primrec.unpair).to_comp)
  have hsearch : Nat.Partrec fun n =>
      (Part.assert (pred n) fun _ => Part.some 0 : Part ℕ) := by
    apply Partrec.nat_iff.mp
    exact (hpred.map (Computable.const 0).to₂).of_eq fun n => Part.ext fun k => by
      simp [Part.mem_map_iff, Part.mem_assert_iff, eq_comm]
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hsearch
  let evalTest (a : α) (n : ℕ) :=
    code.evaln n.unpair.1 (Nat.pair (Encodable.encode a) n.unpair.2)
  have hevalTest : Computable₂ evalTest :=
    Nat.Partrec.Code.primrec_evaln.to_comp.comp
      ((((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd).pair
        (Computable.const code)).pair
        (Primrec₂.natPair.to_comp.comp (Computable.encode.comp Computable.fst)
          ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd)))
  let test (a : α) (n : ℕ) := (evalTest a n).map fun _ => witness n.unpair.2
  have htest : Computable₂ test :=
    Computable.option_map hevalTest ((hw.comp
      ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd)).comp Computable.fst).to₂
  let f (a : α) := Nat.rfindOpt (test a)
  have hsound (a : α) (b : β) (hb : b ∈ f a) : p (a, b) := by
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
    obtain ⟨v, hv, rfl⟩ := Option.mem_map.mp hn
    change v ∈ code.evaln n.unpair.1 (Nat.pair (Encodable.encode a) n.unpair.2) at hv
    have he := Nat.Partrec.Code.evaln_sound hv
    rw [hcode] at he
    obtain ⟨hp', _⟩ := Part.mem_assert_iff.mp he
    simpa [pred] using hp'
  refine ⟨f, Partrec.rfindOpt htest, hsound, fun a => ⟨?_, ?_⟩⟩
  · intro hd
    exact ⟨(f a).get hd, hsound _ _ (Part.get_mem hd)⟩
  · rintro ⟨b, hb⟩
    have he : 0 ∈ code.eval (Nat.pair (Encodable.encode a) (Encodable.encode b)) := by
      rw [hcode]
      exact Part.mem_assert_iff.mpr ⟨by simpa [pred, hs] using hb, Part.mem_some_iff.mpr rfl⟩
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp he
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair k (Encodable.encode b), b, ?_⟩
    exact Option.mem_map.mpr ⟨0, by simpa [evalTest] using hk, by simp [hs]⟩

private theorem rePred_exists_encoded {α β : Type} [Denumerable α]
    [Primcodable β] [Inhabited β] {p : α × β → Prop} (hp : REPred p) :
    REPred fun a => ∃ b, p (a, b) := by
  obtain ⟨_, hf, _, hdom⟩ := partrec_find_witness hp
  exact hf.dom_re.of_eq hdom

private theorem rePred_encodedRel {α : Type} [Primcodable α] {Eqv : Term → Term → Prop}
    (hre : REPred fun n : ℕ =>
      ∃ t u : Term, Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ Eqv t u)
    {f g : α → Term} (hf : Computable fun a => encodeTerm (f a))
    (hg : Computable fun a => encodeTerm (g a)) : REPred fun a => Eqv (f a) (g a) :=
  REPred.of_eq (hre.comp (Primrec₂.natPair.to_comp.comp hf hg)) fun a => by
    constructor
    · rintro ⟨t, u, he, htu⟩
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp he
      rwa [encodeTerm_injective h1, encodeTerm_injective h2] at htu
    · exact fun h => ⟨_, _, rfl, h⟩

private theorem bitTermRaw_denote_injective (n : ℕ) :
    Function.Injective (fun b : Fin n → Bool => denoteTerm (BitstringAntichain.bitTermRaw (List.ofFn b))) := by
  intro b c he
  have hsing : ({b} : Finset (Fin n → Bool)).sup (fun bits =>
      denoteTerm (BitstringAntichain.bitTerm (List.ofFn bits))) =
      ({c} : Finset (Fin n → Bool)).sup (fun bits =>
      denoteTerm (BitstringAntichain.bitTerm (List.ofFn bits))) := by
    simpa only [Finset.sup_singleton, BitstringAntichain.bitTerm_denote] using he
  exact Finset.singleton_injective (BitstringAntichain.finset_sup_bitTerm_injective n hsing)

private theorem bitTermRaw_denote_ne_of_length {bs cs : List Bool}
    (hlen : bs.length = cs.length) (hne : bs ≠ cs) :
    denoteTerm (BitstringAntichain.bitTermRaw bs) ≠
      denoteTerm (BitstringAntichain.bitTermRaw cs) := by
  intro he
  let c : Fin bs.length → Bool := fun i => cs.get (Fin.cast hlen i)
  have hc : List.ofFn c = cs := by
    rw [← List.ofFn_congr hlen.symm cs.get, List.ofFn_get]
  have hget : bs.get = c := bitTermRaw_denote_injective _ (by simpa [hc, List.ofFn_get] using he)
  exact hne (by rw [← hc, ← hget, List.ofFn_get])

/-- Every sound recursively enumerable relation leaves a single divergent gate
whose families of bit strings have exponentially many unmerged members at
linear leaf count. Congruence and the equivalence laws are unnecessary. -/
theorem re_bottom_exponential_separation (Eqv : Term → Term → Prop)
    (hsound : ∀ {t u : Term}, Eqv t u → denoteTerm t = denoteTerm u)
    (hre : REPred fun n : ℕ =>
      ∃ t u : Term, Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ Eqv t u) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ xs : (Fin n → Bool) → Term,
      (∀ i, denoteTerm (xs i) = ⊥ ∧ (xs i).leafCount = B + bitEncodingStride * n) ∧
      ∀ i j, i ≠ j → ¬ Eqv (xs i) (xs j) := by
  classical
  obtain ⟨U, hU⟩ := exists_universal
  let payload := BitstringAntichain.bitTermRaw
  let gated (c : Nat.Partrec.Code) (bs : List Bool) := gateTerm (haltTerm U c) (payload bs)
  let collision (c : Nat.Partrec.Code) :=
    ∃ w : List Bool × List Bool, w.1.length = w.2.length ∧ w.1 ≠ w.2 ∧
      Eqv (gated c w.1) (gated c w.2)
  have he (c : Nat.Partrec.Code) : denoteTerm (haltTerm U c) = natCode.val (c.eval 0) := by
    change Behavior.app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
    rw [denote_numTerm, hU]
  have hcollision : REPred collision := by
    refine rePred_exists_encoded (p := fun a : Nat.Partrec.Code × (List Bool × List Bool) => a.2.1.length = a.2.2.length ∧
      a.2.1 ≠ a.2.2 ∧ Eqv (gated a.1 a.2.1) (gated a.1 a.2.2)) ?_
    let α := Nat.Partrec.Code × (List Bool × List Bool)
    have hdec : Computable fun a : α =>
        decide (a.2.1.length = a.2.2.length ∧ a.2.1 ≠ a.2.2) :=
      ((Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).and
          (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).not).decide.to_comp
    have hf : Computable fun a : α => encodeTerm (gated a.1 a.2.1) :=
      computable_encodeGate ((computable_haltTerm U).comp Computable.fst)
        (computable_encodeBitTerm.comp (Computable.fst.comp Computable.snd))
    have hg : Computable fun a : α => encodeTerm (gated a.1 a.2.2) :=
      computable_encodeGate ((computable_haltTerm U).comp Computable.fst)
        (computable_encodeBitTerm.comp (Computable.snd.comp Computable.snd))
    exact (Partrec.cond hdec (rePred_encodedRel hre hf hg) Partrec.none).of_eq fun a => by
      apply Part.ext
      intro v
      by_cases h : a.2.1.length = a.2.2.length ∧ a.2.1 ≠ a.2.2
      · simp [h.1, h.2, Part.mem_assert_iff]
      · simp only [h, decide_false, Bool.cond_false, Part.notMem_none, Part.mem_assert_iff,
          Part.mem_some_iff, false_iff]
        rintro ⟨⟨heq, hne, _⟩, _⟩
        exact h ⟨heq, hne⟩
  have hmiss : ∃ c, ¬ (c.eval 0).Dom ∧ ¬ collision c := by
    by_contra! hall
    apply ComputablePred.halting_problem_not_re 0
    refine hcollision.of_eq fun c => ⟨?_, hall c⟩
    rintro ⟨⟨bs, cs⟩, hlen, hne, hc⟩ hd
    have hnum : denoteTerm (haltTerm U c) = num ((c.eval 0).get hd) :=
      (he c).trans (natCode.val_of_mem (Part.get_mem hd))
    have hsame := hsound hc
    change denoteTerm (gateTerm (haltTerm U c) (payload bs)) =
      denoteTerm (gateTerm (haltTerm U c) (payload cs)) at hsame
    rw [denote_gateTerm_num hnum, denote_gateTerm_num hnum] at hsame
    exact bitTermRaw_denote_ne_of_length hlen hne hsame
  obtain ⟨c, hdom, hnc⟩ := hmiss
  refine ⟨(gateTerm (haltTerm U c) Term.top).leafCount, fun n =>
    ⟨fun b => gated c (List.ofFn b), fun b => ⟨?_, ?_⟩, ?_⟩⟩
  · exact denote_gateTerm_bot ((he c).trans (natCode.val_of_not_dom hdom)) _
  · simp only [gated, gateTerm, Term.leafCount_app, payload,
      BitstringAntichain.bitTermRaw_leafCount, List.length_ofFn, bitEncodingStride]
    ring
  · intro i j hij h
    exact hnc ⟨(List.ofFn i, List.ofFn j), by simp,
      fun hlist => hij (List.ofFn_injective hlist), h⟩

/-- In particular, any size-nonincreasing sound normalizer with a recursively
enumerable equality of outputs retains exponentially many bottom outputs. -/
theorem re_normalizer_bottom_exponential (nf : Term → Term)
    (hsound : ∀ t, denoteTerm (nf t) = denoteTerm t)
    (hsize : ∀ t, (nf t).leafCount ≤ t.leafCount)
    (hre : REPred fun n : ℕ => ∃ t u : Term,
      Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ nf t = nf u) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ xs : (Fin n → Bool) → Term,
      Function.Injective xs ∧
      ∀ i, denoteTerm (xs i) = ⊥ ∧ (xs i).leafCount ≤ B + bitEncodingStride * n := by
  obtain ⟨B, h⟩ := re_bottom_exponential_separation (fun t u => nf t = nf u)
    (fun {t u} he => (hsound t).symm.trans ((congrArg denoteTerm he).trans (hsound u))) hre
  refine ⟨B, fun n => ?_⟩
  obtain ⟨xs, hxs, hne⟩ := h n
  exact ⟨nf ∘ xs, fun i j he => Classical.byContradiction fun hij => hne i j hij he,
    fun i => ⟨(hsound _).trans (hxs i).1, (hsize _).trans (hxs i).2.le⟩⟩

open Classical in
/-- If reaching a common reduct is recursively enumerable, the full
Knuth–Bendix ball contains exponentially many irreducible bottom terms.
The rewrite system can be nonconfluent. -/
theorem re_kb_bottom_ball_exponential (R : SchematicSystem) {m : ℕ} (G : FiniteEGraph m)
    (hre : REPred fun n : ℕ => ∃ t u : Term,
      Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ ∃ v, KBSteps R G t v ∧ KBSteps R G u v) :
    ∃ B : ℕ, ∀ n : ℕ, 2 ^ n ≤
      ((kbBall R G (B + bitEncodingStride * n)).filter fun t => denoteTerm t = ⊥).card := by
  classical
  let Eqv (t u : Term) := ∃ v, KBSteps R G t v ∧ KBSteps R G u v
  have hs {t u} (h : Eqv t u) : denoteTerm t = denoteTerm u := by
    obtain ⟨v, ht, hu⟩ := h
    exact (KBSteps.sound ht).trans (KBSteps.sound hu).symm
  obtain ⟨B, hB⟩ := re_bottom_exponential_separation Eqv hs hre
  refine ⟨B, fun n => ?_⟩
  obtain ⟨xs, hxs, hne⟩ := hB n
  choose nf hsteps hirr hden hsize using fun i => exists_kbIrred_of_term R G (xs i)
  have hmem (i : Fin n → Bool) :
      nf i ∈ (kbBall R G (B + bitEncodingStride * n)).filter fun t => denoteTerm t = ⊥ :=
    Finset.mem_filter.mpr ⟨mem_kbBall_iff.mpr ⟨(hsize i).trans (hxs i).2.le, hirr i⟩,
      (hden i).trans (hxs i).1⟩
  have hinj : Function.Injective nf := by
    intro i j h
    by_contra hij
    exact hne i j hij ⟨nf i, hsteps i, h ▸ hsteps j⟩
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n → Bool)))
    nf (fun i _ => hmem i) hinj.injOn
  simpa [Fintype.card_bool, Fintype.card_fin] using hcard

section DivDiagonal

open Observation ClosedLambda
open scoped Hstar.ClosedLambda

private def wordValue : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * wordValue bs + b.toNat

private theorem wordValue_inj_of_length {bs cs : List Bool}
    (hlen : bs.length = cs.length) (heq : wordValue bs = wordValue cs) : bs = cs := by
  induction bs generalizing cs with
  | nil => simpa using hlen.symm
  | cons b bs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hl : bs.length = cs.length := Nat.succ.inj hlen
      cases b <;> cases c <;> simp only [wordValue, Bool.toNat, Bool.cond_true, Bool.cond_false] at heq <;> try omega
      · exact congrArg (List.cons false) (ih hl (by omega))
      · exact congrArg (List.cons true) (ih hl (by omega))

private noncomputable def digitBehavior (b : Bool) : Behavior :=
  lam1 (cst addC ⋆ (cst addC ⋆ v0 ⋆ v0) ⋆ cst (num b.toNat))

private theorem digitBehavior_num (b : Bool) (n : ℕ) :
    Behavior.app (digitBehavior b) (num n) = num (2 * n + b.toNat) := by
  unfold digitBehavior
  rw [show Behavior.app (lam1 (cst addC ⋆ (cst addC ⋆ v0 ⋆ v0) ⋆ cst (num b.toNat)))
      (num n) = Behavior.app (Behavior.app addC (Behavior.app (Behavior.app addC (num n)) (num n)))
        (num b.toNat) by beta, add_num, add_num, two_mul]

private noncomputable def wordTerm : List Bool → Term
  | [] => .k
  | b :: bs => .app (termOf (digitBehavior b)) (wordTerm bs)

private theorem denote_wordTerm (bs : List Bool) :
    denoteTerm (wordTerm bs) = num (wordValue bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Behavior.app (Algebra.denote (termOf (digitBehavior b))) (denoteTerm (wordTerm bs)) = _
    rw [denote_termOf, ih, digitBehavior_num]
    rfl

private theorem wordTerm_leafCount_le (bs : List Bool) :
    (wordTerm bs).leafCount ≤ 1 +
      max (termOf (digitBehavior false)).leafCount (termOf (digitBehavior true)).leafCount * bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : (termOf (digitBehavior b)).leafCount ≤
        max (termOf (digitBehavior false)).leafCount (termOf (digitBehavior true)).leafCount := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [wordTerm, Term.leafCount_app, List.length_cons, Nat.mul_succ]
    omega

private theorem computable_wordValue : Computable wordValue := by
  let step (b : Bool) (n : ℕ) := 2 * n + b.toNat
  have hb : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by cases b <;> rfl
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => step p.1 p.2) :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (hb.comp Primrec.fst)).comp Primrec.snd
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).to_comp.of_eq fun bs => ?_
  change bs.foldr step 0 = _
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons, ih]; rfl

private theorem computable_encodeWordTerm : Computable (fun bs => encodeTerm (wordTerm bs)) := by
  let digit (b : Bool) := encodeTerm (termOf (digitBehavior b))
  let step (b : Bool) (n : ℕ) := Nat.pair (digit b) n + 3
  have hd : Primrec digit :=
    (Primrec.cond Primrec.id (Primrec.const (digit true)) (Primrec.const (digit false))).of_eq
      fun b => by cases b <;> rfl
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => step p.1 p.2) :=
    (primrec_encodeApp.comp (hd.comp Primrec.fst) Primrec.snd).comp Primrec.snd
  refine (Primrec.list_foldr Primrec.id (Primrec.const (encodeTerm .k)) hstep).to_comp.of_eq fun bs => ?_
  change bs.foldr step (encodeTerm .k) = _
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons, ih]; rfl

private def acceptEqual (n : ℕ) : Part ℕ :=
  if n.unpair.1 = n.unpair.2 then Part.some 0 else Part.none

private theorem partrec_acceptEqual : Nat.Partrec acceptEqual := by
  apply Partrec.nat_iff.mp
  exact Partrec.cond
    ((Primrec.eq.comp Primrec.fst Primrec.snd).decide.comp Primrec.unpair).to_comp
    (Decidable.Partrec.const' (Part.some 0)) Partrec.none |>.of_eq fun n => by
      simp [acceptEqual]

private noncomputable def selectWord (test : Behavior) : Behavior :=
  lam2 (cst force ⋆ v1 ⋆ (cst (lam3 (v2 ⋆ (cst pairC ⋆ v0 ⋆ v1))) ⋆ cst test ⋆ v0))

private theorem selectWord_spec {code : Nat.Partrec.Code} (hcode : code.eval = acceptEqual)
    (p : Part ℕ) (n : ℕ) :
    Behavior.app (Behavior.app (selectWord (compile code)) (natCode.val p)) (num n) =
      natCode.val (p.bind (fun m => if m = n then Part.some 0 else Part.none)) := by
  have hapo (t x : Behavior) :
      Behavior.app (Behavior.app (selectWord (compile code)) t) x =
        Behavior.app (Behavior.app force t)
          (Behavior.app (Behavior.app (lam3 (v2 ⋆ (cst pairC ⋆ v0 ⋆ v1))) (compile code)) x) := by
    unfold selectWord; beta
  rw [hapo]
  apply force_val
  intro m
  have hb : Behavior.app
      (Behavior.app (Behavior.app (lam3 (v2 ⋆ (cst pairC ⋆ v0 ⋆ v1))) (compile code)) (num n))
      (num m) = Behavior.app (compile code) (Behavior.app (Behavior.app pairC (num m)) (num n)) := by beta
  rw [hb, pair_num, compile_spec, hcode]
  simp [acceptEqual]

open Classical in
private theorem div_natCode_val (p : Part ℕ) :
    Behavior.app Behavior.div (natCode.val p) = if p.Dom then Top.top else ⊥ := by
  classical
  by_cases hp : p.Dom
  · rw [ite_eq_left hp]
    have hc : Observation.Converges (Observation.Code.ofTerm (numTerm (p.get hp))) := by
      rw [Behavior.converges_iff_ne_bot, ← Behavior.denote_eq, denote_numTerm]
      have hval : natCode.val p = num (p.get hp) := natCode.val_of_mem (Part.get_mem hp)
      rw [← hval]
      exact num_val_ne_bot hp
    have hd := Behavior.sound (Observation.div_equiv_top hc)
    rw [Behavior.divApply_eq, ← Behavior.denote_eq, denote_numTerm] at hd
    rwa [natCode.val_of_mem (Part.get_mem hp)]
  · rw [ite_eq_right hp, natCode.val_of_not_dom hp, Behavior.div_bot]

/-- Every sound recursively enumerable relation leaves exponentially many
unmerged literal applications of the convergence tester to divergent terms.
The same closed selector and the same divergent computation work at every
bit length. -/
theorem re_div_exponential_separation (Eqv : Term → Term → Prop)
    (hsound : ∀ {t u : Term}, Eqv t u → denoteTerm t = denoteTerm u)
    (hre : REPred fun n : ℕ =>
      ∃ t u : Term, Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ Eqv t u) :
    ∃ A B : ℕ, 0 < A ∧ ∀ n : ℕ, ∃ xs : (Fin n → Bool) → Term,
      (∀ i, denoteTerm (.app .div (xs i)) = ⊥ ∧
        (Term.app .div (xs i)).leafCount ≤ B + A * n) ∧
      ∀ i j, i ≠ j → ¬ Eqv (.app .div (xs i)) (.app .div (xs j)) := by
  classical
  obtain ⟨U, hU⟩ := exists_universal
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp partrec_acceptEqual
  let selector := termOf (selectWord (compile code))
  let input (c : Nat.Partrec.Code) (bs : List Bool) :=
    Term.app (.app selector (haltTerm U c)) (wordTerm bs)
  let candidate (c : Nat.Partrec.Code) (bs : List Bool) := Term.app .div (input c bs)
  let α := Nat.Partrec.Code × (List Bool × List Bool)
  let collision (a : α) := a.2.1.length = a.2.2.length ∧ a.2.1 ≠ a.2.2 ∧
      Eqv (candidate a.1 a.2.1) (candidate a.1 a.2.2)
  have hdec : Computable fun a : α =>
      decide (a.2.1.length = a.2.2.length ∧ a.2.1 ≠ a.2.2) :=
    ((Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).and
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).not).decide.to_comp
  have hencode : Computable₂ fun c bs => encodeTerm (candidate c bs) :=
    primrec_encodeApp.to_comp.comp (Computable.const _)
      (primrec_encodeApp.to_comp.comp
        (primrec_encodeApp.to_comp.comp (Computable.const _)
          ((computable_haltTerm U).comp Computable.fst))
        (computable_encodeWordTerm.comp Computable.snd))
  have hcollision : REPred collision := by
    have hf : Computable fun a : α => encodeTerm (candidate a.1 a.2.1) :=
      hencode.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hg : Computable fun a : α => encodeTerm (candidate a.1 a.2.2) :=
      hencode.comp Computable.fst (Computable.snd.comp Computable.snd)
    exact (Partrec.cond hdec (rePred_encodedRel hre hf hg) Partrec.none).of_eq fun a => by
      apply Part.ext
      intro v
      by_cases h : a.2.1.length = a.2.2.length ∧ a.2.1 ≠ a.2.2
      · simp [h.1, h.2, Part.mem_assert_iff, collision]
      · simp only [collision, h, decide_false, Bool.cond_false, Part.notMem_none, Part.mem_assert_iff,
          Part.mem_some_iff, false_iff]
        rintro ⟨⟨heq, hne, _⟩, _⟩
        exact h ⟨heq, hne⟩
  obtain ⟨search, hsearch, hfound, hdom⟩ := partrec_find_witness hcollision
  let respond (c : Nat.Partrec.Code) := (search c).map (fun w => wordValue w.1)
  have hrespond : Partrec respond :=
    hsearch.map (computable_wordValue.comp (Computable.fst.comp Computable.snd)).to₂
  have hresp₂ : Partrec₂ (fun c (_ : ℕ) => respond c) := hrespond.comp Computable.fst
  obtain ⟨self, hself⟩ := Nat.Partrec.Code.fixed_point₂ hresp₂
  have he : denoteTerm (haltTerm U self) = natCode.val (respond self) := by
    change Behavior.app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
    rw [denote_numTerm, hU, hself]
  have hspec (bs : List Bool) :
      denoteTerm (candidate self bs) = if
        ((respond self).bind fun m => if m = wordValue bs then Part.some (0 : ℕ) else Part.none).Dom
        then Top.top else ⊥ := by
    change Behavior.app Behavior.div
      (Behavior.app (Behavior.app (Algebra.denote selector)
        (denoteTerm (haltTerm U self))) (denoteTerm (wordTerm bs))) = _
    dsimp only [selector]
    rw [denote_termOf, he, denote_wordTerm, selectWord_spec hcode, div_natCode_val]
  have hnone : ¬ (search self).Dom := by
    intro hd
    let w := (search self).get hd
    obtain ⟨hlen, hne, hcoll⟩ := hfound self w (Part.get_mem hd)
    have hw : respond self = Part.some (wordValue w.1) :=
      Part.eq_some_iff.mpr ((Part.mem_map_iff _).mpr ⟨w, Part.get_mem hd, rfl⟩)
    have hword : wordValue w.1 ≠ wordValue w.2 := fun h => hne (wordValue_inj_of_length hlen h)
    have hs := hsound hcoll
    change denoteTerm (candidate self w.1) = denoteTerm (candidate self w.2) at hs
    simp [hspec, hw, hword] at hs
  let a := max (termOf (digitBehavior false)).leafCount (termOf (digitBehavior true)).leafCount
  let b := Term.div.leafCount + selector.leafCount + (haltTerm U self).leafCount + 1
  refine ⟨a, b, (termOf (digitBehavior false)).leafCount_pos.trans_le (le_max_left _ _), fun n =>
    ⟨fun i => input self (List.ofFn i), fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · change denoteTerm (candidate self (List.ofFn i)) = ⊥
    have hs : search self = Part.none := Part.eq_none_iff'.mpr hnone
    simp [hspec, respond, hs]
  · change (candidate self (List.ofFn i)).leafCount ≤ b + a * n
    have hi := wordTerm_leafCount_le (List.ofFn i)
    simp only [List.length_ofFn] at hi
    simp only [candidate, input, Term.leafCount_app, b, a]
    omega
  · intro i j hne heq
    apply hnone ((hdom self).mpr ?_)
    exact ⟨(List.ofFn i, List.ofFn j), by simp,
      fun h => hne (List.ofFn_injective h), heq⟩

end DivDiagonal

/-- On a successful control computation, join the identity with the
constant combinator; on bottom, retain just the identity. -/
def delayWrapper (t : Term) : Term :=
  .app (.app .j .identity) (gateTerm t .k)

theorem denote_delayWrapper_bot {t : Term} (ht : denoteTerm t = ⊥) :
    denoteTerm (delayWrapper t) = denoteTerm .identity := by
  change Behavior.app (Behavior.app (denoteTerm .j) (denoteTerm .identity))
    (denoteTerm (gateTerm t .k)) = _
  rw [Behavior.j_apply, denote_gateTerm_bot ht, sup_bot_eq]

theorem denote_delayWrapper_num {t : Term} {m : ℕ} (ht : denoteTerm t = num m) :
    denoteTerm (delayWrapper t) = denoteTerm .identity ⊔ denoteTerm .k := by
  change Behavior.app (Behavior.app (denoteTerm .j) (denoteTerm .identity))
    (denoteTerm (gateTerm t .k)) = _
  rw [Behavior.j_apply, denote_gateTerm_num ht]

/-- Iterate the wrapper from the identity. -/
def delayIterate (t : Term) : ℕ → Term
  | 0 => .identity
  | n + 1 => .app (delayWrapper t) (delayIterate t n)

private theorem denote_delayIterate_bot {t : Term} (ht : denoteTerm t = ⊥) (n : ℕ) :
    denoteTerm (delayIterate t n) = denoteTerm .identity := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Behavior.app (denoteTerm (delayWrapper t)) (denoteTerm (delayIterate t n)) = _
    rw [denote_delayWrapper_bot ht, Behavior.identity_apply, ih]

open BitstringAntichain (applyArgs applyArgs_bot applyArgs_sup) in
/-- In the successful branch the probe with n bottom arguments followed by
top succeeds exactly when there are at least n delay steps. -/
private theorem delayIterate_probe {t : Term} {m : ℕ} (ht : denoteTerm t = num m) (a n : ℕ) :
    applyArgs (denoteTerm (delayIterate t a)) (List.replicate n (⊥ : Behavior) ++ [Top.top]) =
      if n ≤ a then Top.top else ⊥ := by
  induction a generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, applyArgs, delayIterate, Nat.le_refl, ite_true]
      exact Behavior.identity_apply _
    | succ n =>
      change applyArgs (Behavior.app (denoteTerm .identity) ⊥)
        (List.replicate n (⊥ : Behavior) ++ [Top.top]) = _
      rw [Behavior.identity_apply, applyArgs_bot, ite_eq_right (Nat.not_succ_le_zero n)]
  | succ a ih =>
    have hstep : denoteTerm (delayIterate t (a + 1)) =
        denoteTerm (delayIterate t a) ⊔ Behavior.app (denoteTerm .k) (denoteTerm (delayIterate t a)) := by
      change Behavior.app (denoteTerm (delayWrapper t)) (denoteTerm (delayIterate t a)) = _
      rw [denote_delayWrapper_num ht, Behavior.sup_app, Behavior.identity_apply]
    rw [hstep, applyArgs_sup]
    cases n with
    | zero =>
      have hi : applyArgs (denoteTerm (delayIterate t a)) [Top.top] = Top.top := by simpa using ih 0
      simp [hi]
    | succ n =>
      have hk : applyArgs (Behavior.app (denoteTerm .k) (denoteTerm (delayIterate t a)))
          (List.replicate (n + 1) (⊥ : Behavior) ++ [Top.top]) =
          applyArgs (denoteTerm (delayIterate t a)) (List.replicate n (⊥ : Behavior) ++ [Top.top]) := by
        simp only [List.replicate_succ, List.cons_append, applyArgs]
        change applyArgs (Behavior.app (Behavior.app (denoteTerm .k)
          (denoteTerm (delayIterate t a))) ⊥) _ = _
        rw [Behavior.k_apply]
      rw [hk, ih, ih]
      by_cases hn : n ≤ a
      · simp [hn]
      · have hn' : ¬ n + 1 ≤ a := by omega
        simp [hn, hn']

private theorem computable_encodeDelayIterate (U : Term) :
    Computable₂ fun c n => encodeTerm (delayIterate (haltTerm U c) n) := by
  have hw : Computable fun c : Nat.Partrec.Code => encodeTerm (delayWrapper (haltTerm U c)) :=
    primrec_encodeApp.to_comp.comp (Computable.const _)
      (computable_encodeGate (computable_haltTerm U) (Computable.const _))
  have hstep : Computable₂ (fun c (p : ℕ × ℕ) =>
      Nat.pair (encodeTerm (delayWrapper (haltTerm U c))) p.2 + 3) :=
    primrec_encodeApp.to_comp.comp (hw.comp Computable.fst) (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec Computable.snd (Computable.const (encodeTerm .identity))
    ((hstep.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)).of_eq ?_
  rintro ⟨c, n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.pair _ _ + 3 = _
    rw [ih]
    rfl

/-- A sound recursively enumerable relation misses one identity wrapper
whose iterations from the identity all remain pairwise unmerged. -/
theorem re_identity_delayIterates (Eqv : Term → Term → Prop)
    (hsound : ∀ {t u : Term}, Eqv t u → denoteTerm t = denoteTerm u)
    (hre : REPred fun n : ℕ =>
      ∃ t u : Term, Nat.pair (encodeTerm t) (encodeTerm u) = n ∧ Eqv t u) :
    ∃ t : Term, denoteTerm t = ⊥ ∧
      (∀ n, denoteTerm (delayIterate t n) = denoteTerm .identity) ∧
      ∀ i j, i ≠ j → ¬ Eqv (delayIterate t i) (delayIterate t j) := by
  classical
  obtain ⟨U, hU⟩ := exists_universal
  let candidate (c : Nat.Partrec.Code) (n : ℕ) := delayIterate (haltTerm U c) n
  let α := Nat.Partrec.Code × (ℕ × ℕ)
  let collision (c : Nat.Partrec.Code) :=
    ∃ w : ℕ × ℕ, w.1 ≠ w.2 ∧ Eqv (candidate c w.1) (candidate c w.2)
  have he (c : Nat.Partrec.Code) : denoteTerm (haltTerm U c) = natCode.val (c.eval 0) := by
    change Behavior.app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
    rw [denote_numTerm, hU]
  have hcollision : REPred collision := by
    refine rePred_exists_encoded (p := fun a : α =>
      a.2.1 ≠ a.2.2 ∧ Eqv (candidate a.1 a.2.1) (candidate a.1 a.2.2)) ?_
    have hdec : Computable fun a : α => decide (a.2.1 ≠ a.2.2) :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).not.decide.to_comp
    have hf : Computable fun a : α => encodeTerm (candidate a.1 a.2.1) :=
      (computable_encodeDelayIterate U).comp Computable.fst (Computable.fst.comp Computable.snd)
    have hg : Computable fun a : α => encodeTerm (candidate a.1 a.2.2) :=
      (computable_encodeDelayIterate U).comp Computable.fst (Computable.snd.comp Computable.snd)
    exact (Partrec.cond hdec (rePred_encodedRel hre hf hg) Partrec.none).of_eq fun a => by
      apply Part.ext
      intro v
      by_cases h : a.2.1 ≠ a.2.2 <;> simp [h, Part.mem_assert_iff]
  have hmiss : ∃ c, ¬ (c.eval 0).Dom ∧ ¬ collision c := by
    by_contra! hall
    apply ComputablePred.halting_problem_not_re 0
    refine hcollision.of_eq fun c => ⟨?_, hall c⟩
    rintro ⟨⟨i, j⟩, hne, hc⟩ hd
    have hnum : denoteTerm (haltTerm U c) = num ((c.eval 0).get hd) :=
      (he c).trans (natCode.val_of_mem (Part.get_mem hd))
    have hn := hsound hc
    change denoteTerm (delayIterate (haltTerm U c) i) = denoteTerm (delayIterate (haltTerm U c) j) at hn
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hp := congrArg (fun f => BitstringAntichain.applyArgs f
        (List.replicate j (⊥ : Behavior) ++ [Top.top])) hn
      simp only [delayIterate_probe hnum, ite_eq_right hij.not_ge, ite_eq_left le_rfl] at hp
      exact Behavior.bot_ne_top hp
    · have hp := congrArg (fun f => BitstringAntichain.applyArgs f
        (List.replicate i (⊥ : Behavior) ++ [Top.top])) hn
      simp only [delayIterate_probe hnum, ite_eq_right hji.not_ge, ite_eq_left le_rfl] at hp
      exact Behavior.bot_ne_top hp.symm
  obtain ⟨c, hdom, hn⟩ := hmiss
  have ht : denoteTerm (haltTerm U c) = ⊥ := (he c).trans (natCode.val_of_not_dom hdom)
  exact ⟨haltTerm U c, ht, denote_delayIterate_bot ht, fun i j hne h => hn ⟨(i, j), hne, h⟩⟩

/-- Joining a payload with its constant-function delay already absorbs a
wrapped occurrence of that payload, in both branches of the controller. -/
theorem delayWrapper_absorbed_by_join {t x : Term}
    (ht : denoteTerm t = ⊥ ∨ ∃ m : ℕ, denoteTerm t = num m) :
    denoteTerm (.app (.app .j (.app (delayWrapper t) x)) (.app .k x)) =
      denoteTerm (.app (.app .j x) (.app .k x)) := by
  change Behavior.app (Behavior.app (denoteTerm .j)
    (Behavior.app (denoteTerm (delayWrapper t)) (denoteTerm x)))
    (Behavior.app (denoteTerm .k) (denoteTerm x)) =
    Behavior.app (Behavior.app (denoteTerm .j) (denoteTerm x))
      (Behavior.app (denoteTerm .k) (denoteTerm x))
  rw [Behavior.j_apply, Behavior.j_apply]
  rcases ht with ht | ⟨m, hm⟩
  · rw [denote_delayWrapper_bot ht, Behavior.identity_apply]
  · rw [denote_delayWrapper_num hm, Behavior.sup_app, Behavior.identity_apply, sup_assoc, sup_idem]

/-- **No computable `DIV` decider:** No computable predicate on encoded closed
SKJ terms can decide `denoteTerm (.app .div t) = TOP`. -/
theorem no_computable_div_decider :
    ¬ ComputablePred fun n : ℕ =>
      ∃ t : Term, encodeTerm t = n ∧ denoteTerm (.app .div t) = Top.top := by
  intro hcomp
  obtain ⟨U, hU⟩ := exists_universal
  refine ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible
      ⟨fun c => encodeTerm (haltTerm U c), computable_haltTerm U, fun c => ?_⟩ hcomp)
  constructor
  · intro hc
    exact ⟨haltTerm U c, rfl, (denoteTerm_div_haltTerm_top_iff hU c).mpr hc⟩
  · rintro ⟨t, ht, htop⟩
    rw [encodeTerm_injective ht] at htop
    exact (denoteTerm_div_haltTerm_top_iff hU c).mp htop

end Hstar.EGraph
