module

public import Hstar.RigidNormalForms
import Hstar.BohmStrictness
import Hstar.EtaProjections
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Rigid heads and uniform bottom probes

`hasRigid external` detects a head belonging to the designated external
variables. Ordinary lambda binders introduce internal variables; ignored
(`kon`) binders consume an argument without introducing a variable.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def Bohm.hasRigid {n : Nat} (external : Fin n → Bool) : Bohm n → Bool
  | .bot | .top => false
  | .join a b => a.hasRigid external || b.hasRigid external
  | .lam b => b.hasRigid (Fin.cases false external)
  | .kon b => b.hasRigid external
  | .head v _ => external v

mutual

def Bohm.topFree {n : Nat} : Bohm n → Bool
  | .bot => true
  | .top => false
  | .join a b => a.topFree && b.topFree
  | .lam b | .kon b => b.topFree
  | .head _ args => args.topFree

def BohmArgs.topFree {n : Nat} : BohmArgs n → Bool
  | .nil => true
  | .cons b bs => b.topFree && bs.topFree

end

mutual

def Bohm.avoids {n : Nat} (hole : Fin n) : Bohm n → Bool
  | .bot | .top => true
  | .join a b => a.avoids hole && b.avoids hole
  | .lam b => b.avoids hole.succ
  | .kon b => b.avoids hole
  | .head v args => decide (v ≠ hole) && args.avoids hole

def BohmArgs.avoids {n : Nat} (hole : Fin n) : BohmArgs n → Bool
  | .nil => true
  | .cons b bs => b.avoids hole && bs.avoids hole

end

mutual

theorem Bohm.denote_eq_of_avoids {n : Nat} (b : Bohm n) (hole : Fin n)
    (h : b.avoids hole = true) (env env' : Fin n → Behavior)
    (he : ∀ i, i ≠ hole → env i = env' i) : b.denote env = b.denote env' := by
  cases b with
  | bot | top => rfl
  | join a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [Bohm.denote_join, Bohm.denote_join,
      a.denote_eq_of_avoids hole ha env env' he, b.denote_eq_of_avoids hole hb env env' he]
  | lam b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.denote_lam_apply, Bohm.denote_lam_apply]
    apply b.denote_eq_of_avoids hole.succ h
    intro i
    exact Fin.cases (fun _ => rfl) (fun j hj => he j (by simpa using hj)) i
  | kon b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.denote_kon_apply, Bohm.denote_kon_apply]
    exact b.denote_eq_of_avoids hole h env env' he
  | head v args =>
    obtain ⟨hv, ha⟩ := Bool.and_eq_true_iff.mp h
    rw [Bohm.denote_head_values, Bohm.denote_head_values, he v (of_decide_eq_true hv),
      args.values_eq_of_avoids hole ha env env' he]

theorem BohmArgs.values_eq_of_avoids {n : Nat} (args : BohmArgs n) (hole : Fin n)
    (h : args.avoids hole = true) (env env' : Fin n → Behavior)
    (he : ∀ i, i ≠ hole → env i = env' i) : args.values env = args.values env' := by
  cases args with
  | nil => rfl
  | cons b bs =>
    obtain ⟨hb, hbs⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ List.cons (b.denote_eq_of_avoids hole hb env env' he)
      (bs.values_eq_of_avoids hole hbs env env' he)

end

theorem Bohm.hasRigid_denote_top {n : Nat} (b : Bohm n) (external : Fin n → Bool)
    (h : b.hasRigid external = true) (env : Fin n → Behavior)
    (he : ∀ i, external i = true → env i = ⊤) : b.denote env = ⊤ := by
  cases b with
  | bot | top => cases h
  | join a b =>
    rw [Bohm.denote_join]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [a.hasRigid_denote_top external h env he, top_sup_eq]
    · rw [b.hasRigid_denote_top external h env he, sup_top_eq]
  | lam b =>
    change b.hasRigid (Fin.cases false external) = true at h
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.denote_lam_apply, Observation.Behavior.top_apply]
    apply b.hasRigid_denote_top (Fin.cases false external) h (Fin.cases x env)
    intro i
    exact Fin.cases (by intro hf; cases hf) (fun j hj => he j hj) i
  | kon b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.denote_kon_apply, Observation.Behavior.top_apply]
    exact b.hasRigid_denote_top external h env he
  | head v args =>
    rw [Bohm.denote_head_values, he v h, Observation.Behavior.applyList_top]

/-- With all root binders consumed, only external heads can escape a bottom
probe. The bound is uniform over the external-variable environment. -/
theorem Bohm.hasRigid_false_bot_probe {n : Nat} (b : Bohm n)
    (external : Fin n → Bool) (ht : b.topFree = true)
    (hr : b.hasRigid external = false) (env : Fin n → Behavior)
    (he : ∀ i, external i = false → env i = ⊥)
    (width : Nat) (hw : b.rootBinders ≤ width) :
    Observation.Behavior.applyList (b.denote env) (List.replicate width ⊥) = ⊥ := by
  cases b with
  | bot => rw [Bohm.denote_bot, Observation.Behavior.applyList_bot]
  | top => cases ht
  | join a b =>
    obtain ⟨hta, htb⟩ := Bool.and_eq_true_iff.mp ht
    have hra : a.hasRigid external = false := by
      exact (Bool.or_eq_false_iff.mp hr).1
    have hrb : b.hasRigid external = false := by
      exact (Bool.or_eq_false_iff.mp hr).2
    rw [Bohm.denote_join, Observation.Behavior.applyList_sup,
      a.hasRigid_false_bot_probe external hta hra env he width ((Nat.le_max_left _ _).trans hw),
      b.hasRigid_false_bot_probe external htb hrb env he width ((Nat.le_max_right _ _).trans hw), sup_idem]
  | lam b =>
    cases width with
    | zero => change b.rootBinders + 1 ≤ 0 at hw; omega
    | succ width =>
      rw [List.replicate_succ, Observation.Behavior.applyList, Bohm.denote_lam_apply]
      change b.hasRigid (Fin.cases false external) = false at hr
      apply b.hasRigid_false_bot_probe (Fin.cases false external) ht hr (Fin.cases ⊥ env) _ width
        (by change b.rootBinders + 1 ≤ width + 1 at hw; omega)
      intro i
      exact Fin.cases (fun _ => rfl) (fun j hj => he j hj) i
  | kon b =>
    cases width with
    | zero => change b.rootBinders + 1 ≤ 0 at hw; omega
    | succ width =>
      rw [List.replicate_succ, Observation.Behavior.applyList, Bohm.denote_kon_apply]
      exact b.hasRigid_false_bot_probe external ht hr env he width
        (by change b.rootBinders + 1 ≤ width + 1 at hw; omega)
  | head v args =>
    rw [Bohm.denote_head_values, he v hr, Observation.Behavior.applyList_bot,
      Observation.Behavior.applyList_bot]

end Hstar
