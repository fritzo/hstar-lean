module

public import Hstar.EtaCompare
import Hstar.BohmStrictness
import Hstar.HeadReadback
import Hstar.NormalReadback
import Mathlib.Order.Fin.Basic

/-!
# Merging two finite head-spine bounds

Matching argument variables retain their value; distinct variables force
BOT. The proof preserves one environment for both comparisons, through
joins and eta expansion. It does not assume a definable general meet.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def spineMeetValue {n : Nat} (env : Fin n → Behavior) (p : Fin n × Fin n) : Behavior :=
  if p.1 = p.2 then env p.1 else ⊥

def extendSpinePairs {n : Nat} (ps : List (Fin n × Fin n)) : List (Fin (n + 1) × Fin (n + 1)) :=
  ps.map (fun p => (p.1.succ, p.2.succ)) ++ [(0, 0)]

theorem spineMeetValue_extend {n : Nat} (ps : List (Fin n × Fin n))
    (env : Fin n → Behavior) (x : Behavior) :
    (extendSpinePairs ps).map (spineMeetValue (Fin.cases x env)) =
      ps.map (spineMeetValue env) ++ [x] := by
  simp only [extendSpinePairs, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  have he : (fun p : Fin n × Fin n =>
      spineMeetValue (Fin.cases x env) (p.1.succ, p.2.succ)) = spineMeetValue env := by
    funext p
    simp only [spineMeetValue, Fin.succ_inj, Fin.cases_succ]
  rw [he]
  simp only [spineMeetValue, ite_true, Fin.cases_zero]

private theorem args_test_spine_meet {n : Nat} (fuel : Nat) (bs : BohmArgs n)
    (ps : List (Fin n × Fin n))
    (h₁ : bs.test (fun b i => etaCompare fuel b i []) (ps.map Prod.fst) = true)
    (h₂ : bs.test (fun b i => etaCompare fuel b i []) (ps.map Prod.snd) = true)
    (env : Fin n → Behavior) :
    List.Forall₂ (· ≤ ·) (bs.values env) (ps.map (spineMeetValue env)) := by
  cases bs with
  | nil =>
    cases ps with
    | nil => exact .nil
    | cons p ps => cases h₁
  | cons b bs =>
    cases ps with
    | nil => cases h₁
    | cons p ps =>
      obtain ⟨hb₁, ht₁⟩ := Bool.and_eq_true_iff.mp h₁
      obtain ⟨hb₂, ht₂⟩ := Bool.and_eq_true_iff.mp h₂
      apply List.Forall₂.cons ?_ (args_test_spine_meet fuel bs ps ht₁ ht₂ env)
      by_cases he : p.1 = p.2
      · simp only [spineMeetValue, he, ite_true]
        simpa only [List.map_nil, applyList, he] using etaCompare_sound fuel b p.1 [] hb₁ env
      · simp only [spineMeetValue, he, ite_false]
        exact (bohm_le_distinct_variables_bot b p.1 p.2 he
          (fun env => etaCompare_sound fuel b p.1 [] hb₁ env)
          (fun env => etaCompare_sound fuel b p.2 [] hb₂ env) env).le

/-- Two successful comparisons with the same head merge their pending slots. -/
theorem etaCompare_spine_meet (fuel : Nat) {n : Nat} (b : Bohm n) (v : Fin n)
    (ps : List (Fin n × Fin n))
    (h₁ : etaCompare fuel b v (ps.map Prod.fst) = true)
    (h₂ : etaCompare fuel b v (ps.map Prod.snd) = true)
    (env : Fin n → Behavior) :
    b.denote env ≤ applyList (env v) (ps.map (spineMeetValue env)) := by
  induction fuel generalizing n b v ps with
  | zero => cases h₁
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact _root_.bot_le
    | top => cases h₁
    | join a b =>
      obtain ⟨ha₁, hb₁⟩ := Bool.and_eq_true_iff.mp h₁
      obtain ⟨ha₂, hb₂⟩ := Bool.and_eq_true_iff.mp h₂
      rw [Bohm.denote_join]
      exact sup_le (ih a v ps ha₁ ha₂ env) (ih b v ps hb₁ hb₂ env)
    | lam b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.lam b).denote env) x ≤
        app (applyList (env v) (ps.map (spineMeetValue env))) x
      rw [Bohm.denote_lam_apply]
      have hc₁ : etaCompare fuel b v.succ ((extendSpinePairs ps).map Prod.fst) = true := by
        simpa only [etaCompare, extendSpinePairs, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil] using h₁
      have hc₂ : etaCompare fuel b v.succ ((extendSpinePairs ps).map Prod.snd) = true := by
        simpa only [etaCompare, extendSpinePairs, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil] using h₂
      have hh := ih b v.succ (extendSpinePairs ps) hc₁ hc₂ (Fin.cases x env)
      rw [Fin.cases_succ, spineMeetValue_extend, applyList_append] at hh
      exact hh
    | kon b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.kon b).denote env) x ≤
        app (applyList (env v) (ps.map (spineMeetValue env))) x
      rw [Bohm.denote_kon_apply]
      have hc₁ : etaCompare fuel (b.rename Fin.succ) v.succ
          ((extendSpinePairs ps).map Prod.fst) = true := by
        simpa only [etaCompare, extendSpinePairs, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil] using h₁
      have hc₂ : etaCompare fuel (b.rename Fin.succ) v.succ
          ((extendSpinePairs ps).map Prod.snd) = true := by
        simpa only [etaCompare, extendSpinePairs, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil] using h₂
      have hh := ih (b.rename Fin.succ) v.succ (extendSpinePairs ps) hc₁ hc₂ (Fin.cases x env)
      rw [Bohm.denote_rename, Fin.cases_succ, spineMeetValue_extend, applyList_append] at hh
      exact hh
    | head w bs =>
      obtain ⟨hw, hbs₁⟩ := Bool.and_eq_true_iff.mp h₁
      have hbs₂ := (Bool.and_eq_true_iff.mp h₂).2
      rw [Bohm.denote_head_values, beq_iff_eq.mp hw]
      apply applyList_mono₂ le_rfl
      exact args_test_spine_meet fuel bs ps hbs₁ hbs₂ env

end Hstar.Observation.Behavior
