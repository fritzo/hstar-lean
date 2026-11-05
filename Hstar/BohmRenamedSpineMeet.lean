module

public import Hstar.EtaCompare
import Hstar.BohmEta
import Hstar.EtaProjections
import Hstar.HeadReadback
import Hstar.NormalReadback
import Mathlib.Order.Fin.Basic

/-!
# Simultaneous spine bounds through arbitrary variable maps

The second comparison may identify variables. A source slot survives only
when its image is the expected target slot. Projection factorization
forces every mismatching argument to BOT, without injectivity assumptions.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

private theorem renamed_distinct_argument_bot (fuel : Nat) {n m : Nat}
    (b : Bohm n) (ρ : Fin n → Fin m) (i : Fin n) (j : Fin m) (hne : ρ i ≠ j)
    (h₁ : etaCompare fuel b i [] = true)
    (h₂ : etaCompare fuel (b.rename ρ) j [] = true)
    (env : Fin n → Behavior) : b.denote env = ⊥ := by
  obtain ⟨p, hp⟩ := etaCompare_projection fuel b i [] h₁
  let testEnv : Fin m → Behavior := fun k => if k = j then ⊥ else ⊤
  have hb := etaCompare_sound fuel (b.rename ρ) j [] h₂ testEnv
  rw [Bohm.denote_rename, hp] at hb
  change app p.denote (testEnv (ρ i)) ≤ testEnv j at hb
  simp only [testEnv, hne, ite_false, ite_true] at hb
  rw [hp]
  exact ((app_mono le_rfl (_root_.le_top : env i ≤ ⊤)).trans hb).antisymm _root_.bot_le

def renamedSpineValue {n m : Nat} (ρ : Fin n → Fin m) (env : Fin n → Behavior)
    (p : Fin n × Fin m) : Behavior := if ρ p.1 = p.2 then env p.1 else ⊥

def extendRenamedPairs {n m : Nat} (ps : List (Fin n × Fin m)) :
    List (Fin (n + 1) × Fin (m + 1)) :=
  ps.map (fun p => (p.1.succ, p.2.succ)) ++ [(0, 0)]

theorem renamedSpineValue_extend {n m : Nat} (ρ : Fin n → Fin m)
    (ps : List (Fin n × Fin m)) (env : Fin n → Behavior) (x : Behavior) :
    (extendRenamedPairs ps).map
        (renamedSpineValue (LambdaKappa.liftRen ρ) (Fin.cases x env)) =
      ps.map (renamedSpineValue ρ env) ++ [x] := by
  simp only [extendRenamedPairs, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def]
  have he : (fun p : Fin n × Fin m =>
      renamedSpineValue (LambdaKappa.liftRen ρ) (Fin.cases x env) (p.1.succ, p.2.succ)) =
      renamedSpineValue ρ env := by
    funext p
    simp only [renamedSpineValue, LambdaKappa.liftRen, Fin.cases_succ, Fin.succ_inj]
  rw [he]
  simp only [renamedSpineValue, LambdaKappa.liftRen, Fin.cases_zero, ite_true]

private theorem args_test_renamed_spine_meet {n m : Nat} (fuel : Nat) (bs : BohmArgs n)
    (ρ : Fin n → Fin m) (ps : List (Fin n × Fin m))
    (h₁ : bs.test (fun b i => etaCompare fuel b i []) (ps.map Prod.fst) = true)
    (h₂ : (bs.rename ρ).test (fun b i => etaCompare fuel b i []) (ps.map Prod.snd) = true)
    (env : Fin n → Behavior) :
    List.Forall₂ (· ≤ ·) (bs.values env) (ps.map (renamedSpineValue ρ env)) := by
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
      apply List.Forall₂.cons ?_ (args_test_renamed_spine_meet fuel bs ρ ps ht₁ ht₂ env)
      by_cases he : ρ p.1 = p.2
      · simp only [renamedSpineValue, he, ite_true]
        exact etaCompare_sound fuel b p.1 [] hb₁ env
      · simp only [renamedSpineValue, he, ite_false]
        exact (renamed_distinct_argument_bot fuel b ρ p.1 p.2 he hb₁ hb₂ env).le

theorem etaCompare_renamed_spine_meet (fuel : Nat) {n m : Nat} (b : Bohm n)
    (ρ : Fin n → Fin m) (v : Fin n) (ps : List (Fin n × Fin m))
    (h₁ : etaCompare fuel b v (ps.map Prod.fst) = true)
    (h₂ : etaCompare fuel (b.rename ρ) (ρ v) (ps.map Prod.snd) = true)
    (env : Fin n → Behavior) :
    b.denote env ≤ applyList (env v) (ps.map (renamedSpineValue ρ env)) := by
  induction fuel generalizing n m b ρ v ps with
  | zero => cases h₁
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact _root_.bot_le
    | top => cases h₁
    | join a b =>
      obtain ⟨ha₁, hb₁⟩ := Bool.and_eq_true_iff.mp h₁
      obtain ⟨ha₂, hb₂⟩ := Bool.and_eq_true_iff.mp h₂
      rw [Bohm.denote_join]
      exact sup_le (ih a ρ v ps ha₁ ha₂ env) (ih b ρ v ps hb₁ hb₂ env)
    | lam b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.lam b).denote env) x ≤
        app (applyList (env v) (ps.map (renamedSpineValue ρ env))) x
      rw [Bohm.denote_lam_apply]
      have hc₁ : etaCompare fuel b v.succ ((extendRenamedPairs ps).map Prod.fst) = true := by
        simpa only [etaCompare, extendRenamedPairs, List.map_append, List.map_map,
          Function.comp_def, List.map_cons, List.map_nil] using h₁
      have hc₂ : etaCompare fuel (b.rename (LambdaKappa.liftRen ρ))
          ((LambdaKappa.liftRen ρ) v.succ) ((extendRenamedPairs ps).map Prod.snd) = true := by
        unfold LambdaKappa.liftRen
        simpa only [etaCompare, Bohm.rename, LambdaKappa.liftRen, Fin.cases_succ,
          extendRenamedPairs, List.map_append, List.map_map,
          Function.comp_def, List.map_cons, List.map_nil] using h₂
      have hh := ih b (LambdaKappa.liftRen ρ) v.succ (extendRenamedPairs ps) hc₁ hc₂ (Fin.cases x env)
      rw [Fin.cases_succ, renamedSpineValue_extend, applyList_append] at hh
      exact hh
    | kon b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.kon b).denote env) x ≤
        app (applyList (env v) (ps.map (renamedSpineValue ρ env))) x
      rw [Bohm.denote_kon_apply]
      have hc₁ : etaCompare fuel (b.rename Fin.succ) v.succ
          ((extendRenamedPairs ps).map Prod.fst) = true := by
        simpa only [etaCompare, extendRenamedPairs, List.map_append, List.map_map,
          Function.comp_def, List.map_cons, List.map_nil] using h₁
      have he : (b.rename Fin.succ).rename (LambdaKappa.liftRen ρ) =
          (b.rename ρ).rename Fin.succ := by
        rw [Bohm.rename_comp, Bohm.rename_comp]
        rfl
      have hc₂ : etaCompare fuel ((b.rename Fin.succ).rename (LambdaKappa.liftRen ρ))
          ((LambdaKappa.liftRen ρ) v.succ) ((extendRenamedPairs ps).map Prod.snd) = true := by
        rw [he]
        simpa only [etaCompare, Bohm.rename, LambdaKappa.liftRen, Fin.cases_succ,
          extendRenamedPairs, List.map_append, List.map_map,
          Function.comp_def, List.map_cons, List.map_nil] using h₂
      have hh := ih (b.rename Fin.succ) (LambdaKappa.liftRen ρ) v.succ
        (extendRenamedPairs ps) hc₁ hc₂ (Fin.cases x env)
      rw [Bohm.denote_rename, Fin.cases_succ, renamedSpineValue_extend, applyList_append] at hh
      exact hh
    | head w bs =>
      obtain ⟨hw, hbs₁⟩ := Bool.and_eq_true_iff.mp h₁
      have hbs₂ := (Bool.and_eq_true_iff.mp h₂).2
      rw [Bohm.denote_head_values, beq_iff_eq.mp hw]
      apply applyList_mono₂ le_rfl
      exact args_test_renamed_spine_meet fuel bs ρ ps hbs₁ hbs₂ env

end Hstar.Observation.Behavior
