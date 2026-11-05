module

public import Hstar.BohmRename
import Hstar.HeadReadback
import Hstar.NormalReadback
import Mathlib.Order.Fin.Basic

/-!
# Finite eta comparison against a variable or I

Success is a checked order certificate. Failure will be used by the
canonical separation argument; this module does not yet assert that every
failure has a generated witness. Fuel only bounds recursion on the finite
source tree, and kappa introduces a fresh unused binder by renaming.
-/

@[expose] public section

namespace Hstar

def BohmArgs.test {n : Nat} (check : Bohm n → Fin n → Bool) :
    BohmArgs n → List (Fin n) → Bool
  | .nil, [] => true
  | .cons b bs, v :: vs => check b v && bs.test check vs
  | _, _ => false

def etaCompare : (fuel : Nat) → {n : Nat} → Bohm n → Fin n → List (Fin n) → Bool
  | 0, _, _, _, _ => false
  | _fuel + 1, _, .bot, _, _ => true
  | _fuel + 1, _, .top, _, _ => false
  | fuel + 1, _, .join a b, v, xs => etaCompare fuel a v xs && etaCompare fuel b v xs
  | fuel + 1, _, .lam b, v, xs =>
      etaCompare fuel b v.succ (xs.map Fin.succ ++ [0])
  | fuel + 1, _, .kon b, v, xs =>
      etaCompare fuel (b.rename Fin.succ) v.succ (xs.map Fin.succ ++ [0])
  | fuel + 1, _, .head w bs, v, xs =>
      (w == v) && bs.test (fun b i => etaCompare fuel b i []) xs

def identityCompare : Nat → Bohm 0 → Bool
  | 0, _ => false
  | _fuel + 1, .bot => true
  | _fuel + 1, .top => false
  | fuel + 1, .join a b => identityCompare fuel a && identityCompare fuel b
  | fuel + 1, .lam b => etaCompare fuel b 0 []
  | fuel + 1, .kon b => etaCompare fuel (b.rename (m := 1) Fin.elim0) 0 []
  | _fuel + 1, .head v _ => Fin.elim0 v

theorem BohmArgs.test_failed_argument {n : Nat} (check : Bohm n → Fin n → Bool)
    (bs : BohmArgs n) (vs : List (Fin n))
    (hlen : bs.elems.length = vs.length) (h : bs.test check vs = false) :
    ∃ (as cs : List (Bohm n)) (is js : List (Fin n)) (b : Bohm n) (i : Fin n),
      bs.elems = as ++ b :: cs ∧ vs = is ++ i :: js ∧
      as.length = is.length ∧ cs.length = js.length ∧ check b i = false := by
  cases bs with
  | nil =>
    cases vs with
    | nil => cases h
    | cons v vs => cases hlen
  | cons b bs =>
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      have ht : bs.elems.length = vs.length := Nat.succ.inj hlen
      rcases Bool.and_eq_false_iff.mp h with hb | hbs
      · exact ⟨[], bs.elems, [], vs, b, v, rfl, rfl, rfl, ht, hb⟩
      · obtain ⟨as, cs, is, js, a, i, ha, hi, hl, hr, hf⟩ :=
          BohmArgs.test_failed_argument check bs vs ht hbs
        exact ⟨b :: as, cs, v :: is, js, a, i, congrArg (List.cons b) ha,
          congrArg (List.cons v) hi, congrArg Nat.succ hl, hr, hf⟩

namespace Observation.Behavior

theorem eta_values_extend {n : Nat} (env : Fin n → Behavior) (x : Behavior)
    (xs : List (Fin n)) :
    (xs.map Fin.succ ++ [0]).map (Fin.cases x env : Fin (n + 1) → Behavior) =
      xs.map env ++ [x] := by
  simp only [List.map_append, List.map_map, Function.comp_def, Fin.cases_succ,
    List.map_cons, List.map_nil, Fin.cases_zero]

private theorem args_test_sound {n : Nat} (check : Bohm n → Fin n → Bool)
    (env : Fin n → Behavior)
    (hcheck : ∀ b i, check b i = true → b.denote env ≤ env i)
    (bs : BohmArgs n) (vs : List (Fin n)) (h : bs.test check vs = true) :
    List.Forall₂ (· ≤ ·) (bs.values env) (vs.map env) := by
  cases bs with
  | nil =>
    cases vs with
    | nil => exact .nil
    | cons v vs => cases h
  | cons b bs =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      obtain ⟨hb, hbs⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (hcheck b v hb) (args_test_sound check env hcheck bs vs hbs)

private theorem eta_spine_extend {n : Nat} (env : Fin n → Behavior)
    (x : Behavior) (v : Fin n) (xs : List (Fin n)) :
    applyList ((Fin.cases x env : Fin (n + 1) → Behavior) v.succ)
      ((xs.map Fin.succ ++ [0]).map (Fin.cases x env : Fin (n + 1) → Behavior)) =
        app (applyList (env v) (xs.map env)) x := by
  simp only [Fin.cases_succ, List.map_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, Fin.cases_zero, applyList_append, applyList]

theorem etaCompare_sound (fuel : Nat) {n : Nat} (b : Bohm n) (v : Fin n)
    (xs : List (Fin n)) (h : etaCompare fuel b v xs = true) (env : Fin n → Behavior) :
    b.denote env ≤ applyList (env v) (xs.map env) := by
  induction fuel generalizing n b v xs with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact _root_.bot_le
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [Bohm.denote_join]
      exact sup_le (ih a v xs ha env) (ih b v xs hb env)
    | lam b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.lam b).denote env) x ≤ app (applyList (env v) (xs.map env)) x
      rw [Bohm.denote_lam_apply]
      have hb := ih b v.succ (xs.map Fin.succ ++ [0]) h (Fin.cases x env)
      rw [eta_spine_extend] at hb
      exact hb
    | kon b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.kon b).denote env) x ≤ app (applyList (env v) (xs.map env)) x
      rw [Bohm.denote_kon_apply]
      have hb := ih (b.rename Fin.succ) v.succ (xs.map Fin.succ ++ [0]) h (Fin.cases x env)
      rw [eta_spine_extend, Bohm.denote_rename] at hb
      exact hb
    | head w bs =>
      obtain ⟨hw, hbs⟩ := Bool.and_eq_true_iff.mp h
      have hwv : w = v := beq_iff_eq.mp hw
      rw [Bohm.denote_head_values, hwv]
      apply applyList_mono₂ le_rfl
      exact args_test_sound _ env (fun b i hb => ih b i [] hb env) bs xs hbs

theorem identityCompare_sound (fuel : Nat) (b : Bohm 0)
    (h : identityCompare fuel b = true) : b.denote Fin.elim0 ≤ Algebra.denote .identity := by
  induction fuel generalizing b with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact _root_.bot_le
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [Bohm.denote_join]
      exact sup_le (ih a ha) (ih b hb)
    | lam b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.lam b).denote Fin.elim0) x ≤ app (Algebra.denote .identity) x
      rw [Bohm.denote_lam_apply, identity_apply]
      exact etaCompare_sound fuel b 0 [] h (Fin.cases x Fin.elim0)
    | kon b =>
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.kon b).denote Fin.elim0) x ≤ app (Algebra.denote .identity) x
      rw [Bohm.denote_kon_apply, identity_apply]
      have hb := etaCompare_sound fuel (b.rename (m := 1) Fin.elim0) 0 [] h (Fin.cases x Fin.elim0)
      rw [Bohm.denote_rename] at hb
      have he : (fun i : Fin 0 => (Fin.cases x Fin.elim0 : Fin 1 → Behavior) (Fin.elim0 i)) =
          Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      rw [he] at hb
      exact hb
    | head v _ => exact Fin.elim0 v

theorem identityCompare_false_of_not_le (fuel : Nat) (b : Bohm 0)
    (h : ¬ b.denote Fin.elim0 ≤ Algebra.denote .identity) : identityCompare fuel b = false := by
  cases hc : identityCompare fuel b with
  | false => rfl
  | true => exact False.elim (h (identityCompare_sound fuel b hc))

end Observation.Behavior
end Hstar
