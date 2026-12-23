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
