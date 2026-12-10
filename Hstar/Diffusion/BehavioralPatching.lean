module

public import Hstar.Bohm
public import Hstar.Diffusion.BehavioralMetric
import Hstar.Bohm.Cover
import Hstar.Head.Readback
import Hstar.Pair.Enumeration
import Hstar.Pair.JoinObstruction
import Hstar.UniversalAdditivity

/-!
# Finite Böhm patches and nonlinear probes

Under a target, a finite normal patch can keep a missing observation while a
join preserves all existing observations. Finite prefixes of the probe space
give uniform upper bounds on the remaining distance.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- A successful closed probe is retained by one finite normal tree below its
argument. The same tree supplies every use of the input by the probe. -/
theorem lhsAccepts_bohm {c : Term} {target : Behavior} (h : lhsAccepts c target) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ target ∧ lhsAccepts c (b.denote Fin.elim0) := by
  obtain ⟨t, rfl⟩ := ofCode_surjective target
  let context : Context := .appRight (.ofTerm c) .hole
  have obs : Converges (context.fill t) := by
    apply (converges_iff_ne_bot _).mpr
    change app (ofCode (.ofTerm c)) (ofCode t) ≠ ⊥
    simpa only [lhsAccepts, denote_eq] using h
  obtain ⟨b, hb, obs⟩ := context_bohm_approx t context obs
  refine ⟨b, hb, ?_⟩
  have hn := (converges_iff_ne_bot _).mp obs
  change app (ofCode (.ofTerm c)) (ofCode (.ofTerm b.compile)) ≠ ⊥ at hn
  rw [code_compile_bohm] at hn
  simpa only [lhsAccepts, denote_eq] using hn

end Hstar.Observation.Behavior

namespace Hstar.Bohm

/-- Compile a finite normal patch and add it to the current raw term with
the join combinator. -/
def joinPatch (b : Bohm 0) (t : Term) : Term := .app (.app .j t) b.compile

theorem joinPatch_denote (b : Bohm 0) (t : Term) :
    (Algebra.denote (b.joinPatch t) : Observation.Behavior) =
      (Algebra.denote t : Observation.Behavior) ⊔ b.denote Fin.elim0 := by
  change Observation.Behavior.app
    (Observation.Behavior.app (Algebra.denote .j) (Algebra.denote t)) (Algebra.denote b.compile) = _
  rw [Observation.Behavior.j_apply, denote_compile]

theorem joinPatch_appCount (b : Bohm 0) (t : Term) :
    (b.joinPatch t).appCount = t.appCount + b.compile.appCount + 2 := by
  simp only [joinPatch, Term.appCount, Nat.zero_add]
  omega

/-- One witnessed quotient edge implements a finite join patch. Both
representatives have the same application count, so the raw walk can edit
between them even when the direct programs have different sizes. -/
theorem exists_joinPatch_leafEdit (b : Bohm 0) (t : Term) :
    ∃ u v : Term, u.SingleLeafEdit v ∧
      (Algebra.denote u : Observation.Behavior) = Algebra.denote t ∧
      (Algebra.denote v : Observation.Behavior) = Algebra.denote t ⊔ b.denote Fin.elim0 ∧
      u.appCount = 2 * t.appCount + b.compile.appCount + 7 ∧
      v.appCount = 2 * t.appCount + b.compile.appCount + 7 := by
  obtain ⟨u, v, edit, hu, hv, nu, nv⟩ := Term.bounded_leafEdit_bridge
    (Algebra.denote : Term → Observation.Behavior) Algebra.step_sound t (b.joinPatch t)
  rw [b.joinPatch_denote] at hv
  rw [b.joinPatch_appCount] at nu nv
  exact ⟨u, v, edit, hu, hv, by omega, by omega⟩

end Hstar.Bohm

namespace Hstar.Diffusion.GrammarWeights

open Observation.Behavior Filter
open scoped BigOperators Topology

variable {G : GrammarWeights} (critical : 4 * G.app * G.leafWeight ≤ 1)
include critical

/-- A finite patch retaining a specified missing observation gains at least the
prior mass of the probe. The compiled normal tree gives a finite raw implementation of the patch. -/
theorem exists_bohm_patch_of_probe {x target : Observation.Behavior} (hx : x ≤ target)
    {c : Term} (hc : lhsAccepts c target) (miss : ¬ lhsAccepts c x) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ target ∧ lhsAccepts c (b.denote Fin.elim0) ∧
      G.behavioralDist (x ⊔ b.denote Fin.elim0) target ≤
        G.behavioralDist x target - G.infiniteMass c := by
  obtain ⟨b, hb, observed⟩ := lhsAccepts_bohm hc
  refine ⟨b, hb, observed, (G.behavioralDist_sup_le critical hx hb).trans ?_⟩
  exact sub_le_sub_left (G.probeMass_ge_of_mem critical ⟨observed, miss⟩) _

/-- Every positive deficit below the target admits strict improvement by a
finite normal patch. -/
theorem exists_bohm_patch {x target : Observation.Behavior} (hx : x ≤ target)
    (hd : 0 < G.behavioralDist x target) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ target ∧
      G.behavioralDist (x ⊔ b.denote Fin.elim0) target < G.behavioralDist x target := by
  have hn : ¬ target ≤ x := by
    intro h
    simp [behavioralDist, G.directedDist_eq_zero_of_le hx,
      G.directedDist_eq_zero_of_le h] at hd
  obtain ⟨c, hc, hm⟩ := exists_lhs_separator hn
  obtain ⟨b, hb, _, improve⟩ := G.exists_bohm_patch_of_probe critical hx hc hm
  exact ⟨b, hb, improve.trans_lt (sub_lt_self _ (G.infiniteMass_pos critical c))⟩

/-- A probe minimizing application count among all missing observations
can be retained by a finite patch, with guaranteed gain equal to its
grammar mass. -/
theorem exists_bohm_patch_of_smallest_probe {x target : Observation.Behavior}
    (hx : x ≤ target) (strict : x ≠ target) :
    ∃ (c : Term) (b : Bohm 0), lhsAccepts c target ∧ ¬ lhsAccepts c x ∧
      (∀ t : Term, lhsAccepts t target → ¬ lhsAccepts t x → c.appCount ≤ t.appCount) ∧
      b.denote Fin.elim0 ≤ target ∧
      G.behavioralDist (x ⊔ b.denote Fin.elim0) target ≤
        G.behavioralDist x target - G.infiniteMass c := by
  classical
  obtain ⟨w, hw⟩ := exists_lhs_separator (fun h => strict (hx.antisymm h))
  let P (n : ℕ) := ∃ c : Term, c.appCount = n ∧ lhsAccepts c target ∧ ¬ lhsAccepts c x
  have has : ∃ n, P n := ⟨w.appCount, w, rfl, hw⟩
  obtain ⟨c, hc, yes, no⟩ := Nat.find_spec has
  obtain ⟨b, hb, _, gain⟩ := G.exists_bohm_patch_of_probe critical hx yes no
  exact ⟨c, b, yes, no, fun t ht hm => hc ▸ Nat.find_min' has ⟨t, rfl, ht, hm⟩, hb, gain⟩

/-- The mass outside a finite set of probes is the omitted prior mass. -/
theorem probeMass_compl (s : Finset Term) :
    G.probeMass (fun c => c ∉ s) = 1 - ∑ c ∈ s, G.infiniteMass c := by
  classical
  have sumIn : G.probeMass (fun c => c ∈ s) = ∑ c ∈ s, G.infiniteMass c := by
    unfold probeMass
    rw [tsum_eq_sum (s := s) (fun c h => by simp [h])]
    exact Finset.sum_congr rfl fun c hc => by simp [hc]
  have split := G.probeMass_add_of_disjoint (P := fun c => c ∈ s) (Q := fun c => c ∉ s)
    critical (fun _ h => h.2 h.1)
  have total : G.probeMass (fun c => c ∈ s ∨ c ∉ s) = 1 := by
    simp only [probeMass, em, ite_true, G.infiniteMass_sum critical]
  rw [total, sumIn] at split
  linarith

/-- Below the target, agreeing on a finite set of probes bounds the residual
distance by the prior mass outside the set. -/
theorem behavioralDist_le_probeTail {x target : Observation.Behavior} (hx : x ≤ target)
    (s : Finset Term) (covers : ∀ c ∈ s, lhsAccepts c target → lhsAccepts c x) :
    G.behavioralDist x target ≤ G.probeMass (fun c => c ∉ s) := by
  rw [behavioralDist, G.directedDist_eq_zero_of_le hx, zero_add]
  exact G.probeMass_mono critical fun c h hc => h.2 (covers c hc h.1)

/-- A monotone chain of finite normal patches converges in behavioral distance.
At each stage, one finite Böhm tree covers the next depth slice of probes. -/
theorem exists_bohm_patch_chain {x target : Observation.Behavior} (hx : x ≤ target) :
    ∃ (patch : ℕ → Bohm 0) (path : ℕ → Observation.Behavior),
      path 0 = x ∧ (∀ n, (patch n).denote Fin.elim0 ≤ target) ∧
      (∀ n, path (n + 1) = path n ⊔ (patch n).denote Fin.elim0) ∧
      (∀ n, path n ≤ target) ∧ Monotone path ∧
      Tendsto (fun n => G.behavioralDist (path n) target) atTop (𝓝 0) := by
  classical
  have finitePatch (s : Finset Term) : ∃ b : Bohm 0, b.denote Fin.elim0 ≤ target ∧
      ∀ c ∈ s, lhsAccepts c target → lhsAccepts c (b.denote Fin.elim0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.bot, by rw [Bohm.denote_bot]; exact bot_le, by simp⟩
    | @insert c s fresh ih =>
      obtain ⟨b, hb, hcover⟩ := ih
      by_cases hc : lhsAccepts c target
      · obtain ⟨d, hd, hobs⟩ := lhsAccepts_bohm hc
        refine ⟨.join b d, by rw [Bohm.denote_join]; exact sup_le hb hd, ?_⟩
        intro t ht ht'
        rw [Bohm.denote_join]
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact lhsAccepts_mono _ le_sup_right hobs
        · exact lhsAccepts_mono _ le_sup_left (hcover _ ht ht')
      · exact ⟨b, hb, fun t ht ht' => (Finset.mem_insert.mp ht).elim
          (fun ht => False.elim (hc (ht ▸ ht'))) (fun ht => hcover t ht ht')⟩
  choose patch below cover using fun n => finitePatch (Term.depthTerms n)
  let path : ℕ → Observation.Behavior := fun n => Nat.recOn n x (fun k y => y ⊔ (patch k).denote Fin.elim0)
  have bound (n : ℕ) : path n ≤ target := by
    induction n with
    | zero => exact hx
    | succ n ih => exact sup_le ih (below n)
  refine ⟨patch, path, rfl, below, fun _ => rfl, bound,
    monotone_nat_of_le_succ (fun _ => le_sup_left), ?_⟩
  have tail (n : ℕ) : G.behavioralDist (path (n + 1)) target ≤
      1 - ∑ c ∈ Term.depthTerms n, G.infiniteMass c := by
    rw [← G.probeMass_compl critical]
    apply G.behavioralDist_le_probeTail critical (bound (n + 1))
    exact fun c hc ht => lhsAccepts_mono c le_sup_right (cover n c hc ht)
  have sums := Term.tendsto_sum_depthTerms _ (G.summable_infiniteMass critical)
  rw [G.infiniteMass_sum critical] at sums
  have vanishes : Tendsto (fun n => 1 - ∑ c ∈ Term.depthTerms n, G.infiniteMass c) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub sums
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_const_nhds.squeeze vanishes (fun n => ?_) tail
  let := G.behavioralMetric critical
  exact dist_nonneg (x := path (n + 1)) (y := target)

/-- The additional gain of a join is the mass of nonlinear probes that need
both alternatives to succeed. -/
theorem directedDist_sup_eq_add_mixed (x u : Observation.Behavior) :
    G.directedDist (x ⊔ u) x = G.directedDist u x +
      G.probeMass (fun c => lhsAccepts c (x ⊔ u) ∧ ¬ lhsAccepts c x ∧ ¬ lhsAccepts c u) := by
  classical
  unfold directedDist
  rw [← G.probeMass_add_of_disjoint critical]
  · congr 1
    funext c
    apply propext
    have h := lhsAccepts_mono c (le_sup_right : u ≤ x ⊔ u)
    tauto
  · intro c
    tauto

/-- Two single-field Church pairs exhibit both strict extra gain under their
join target and a new false positive when the target is the second pair. -/
theorem exists_mixed_probe_bonus_and_false_positive :
    ∃ (x u : Observation.Behavior) (c : Term),
      ¬ x ≤ u ∧ ¬ lhsAccepts c x ∧ ¬ lhsAccepts c u ∧ lhsAccepts c (x ⊔ u) ∧
      G.behavioralDist (x ⊔ u) (x ⊔ u) <
        G.behavioralDist x (x ⊔ u) - G.directedDist u x ∧
      G.directedDist x u < G.directedDist (x ⊔ u) u := by
  let i : Observation.Behavior := Algebra.denote .identity
  let x : Observation.Behavior := Algebra.pair i ⊥
  let u : Observation.Behavior := Algebra.pair ⊥ i
  obtain ⟨c, hc⟩ := exists_term twoFieldTest
  obtain ⟨obsX, obsU, obsJoin, _⟩ := identity_pair_additivity_counterexample
  have hX : ¬ lhsAccepts c x := fun h => h (hc ▸ obsX)
  have hU : ¬ lhsAccepts c u := fun h => h (hc ▸ obsU)
  have hJoin : lhsAccepts c (x ⊔ u) := by
    rw [lhsAccepts, hc, show Observation.Behavior.app twoFieldTest (x ⊔ u) = i from obsJoin]
    exact identity_ne_bot
  have apart : ¬ x ≤ u := by
    intro h
    have hs := app_mono h (le_refl (Algebra.denote .k : Observation.Behavior))
    change Observation.Behavior.app (Algebra.pair i ⊥) (Algebra.denote .k) ≤
      Observation.Behavior.app (Algebra.pair ⊥ i) (Algebra.denote .k) at hs
    rw [Observation.Behavior.pair_apply, Observation.Behavior.pair_apply, k_apply, k_apply] at hs
    exact identity_ne_bot (hs.antisymm bot_le)
  have pos : 0 < G.probeMass (fun d => lhsAccepts d (x ⊔ u) ∧ ¬ lhsAccepts d x ∧ ¬ lhsAccepts d u) :=
    (G.infiniteMass_pos critical c).trans_le (G.probeMass_ge_of_mem critical ⟨hJoin, hX, hU⟩)
  refine ⟨x, u, c, apart, hX, hU, hJoin, ?_, ?_⟩
  · rw [G.behavioralDist_add_of_le critical le_sup_left le_rfl,
      G.directedDist_sup_eq_add_mixed critical]
    linarith
  · rw [sup_comm x u, G.directedDist_sup_eq_add_mixed critical]
    apply lt_add_of_pos_right
    rw [sup_comm u x]
    exact (G.infiniteMass_pos critical c).trans_le
      (G.probeMass_ge_of_mem critical ⟨hJoin, hU, hX⟩)

end Hstar.Diffusion.GrammarWeights
