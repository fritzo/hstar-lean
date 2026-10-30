module

public import Hstar.RigidNormalForms

/-!
# Consuming active binders without counting a trailing constant wrapper

Ignored binders after the last ordinary lambda need no arguments to leave
a rigid tree. This sharper bound avoids charging a generated N-argument
constant wrapper against the source's normalization budget.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def Bohm.rigidDepth {n : Nat} : Bohm n → Nat
  | .bot | .top | .head _ _ => 0
  | .join a b => max a.rigidDepth b.rigidDepth
  | .lam b => b.rigidDepth + 1
  | .kon b => if b.rigidDepth = 0 then 0 else b.rigidDepth + 1

theorem Rigid.rigidDepth_toBohm {n : Nat} (t : Rigid n) : t.toBohm.rigidDepth = 0 := by
  induction t with
  | bot | top | head => rfl
  | join a b ha hb => simp only [Rigid.toBohm, Bohm.rigidDepth, ha, hb, Nat.max_self]
  | kon b hb => simp only [Rigid.toBohm, Bohm.rigidDepth, hb, ite_true]

theorem Bohm.rigidDepth_le_rootBinders {n : Nat} (t : Bohm n) :
    t.rigidDepth ≤ t.rootBinders :=
  match t with
  | .bot | .top | .head _ _ => le_rfl
  | .join a b => max_le
      (a.rigidDepth_le_rootBinders.trans (Nat.le_max_left _ _))
      (b.rigidDepth_le_rootBinders.trans (Nat.le_max_right _ _))
  | .lam b => Nat.add_le_add_right b.rigidDepth_le_rootBinders 1
  | .kon b => by
    change (if b.rigidDepth = 0 then 0 else b.rigidDepth + 1) ≤ b.rootBinders + 1
    split
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right b.rigidDepth_le_rootBinders 1

def Bohm.runRigidDepth {n m : Nat} (env : Fin n → Rigid m)
    (t : Bohm n) (xs : List (Rigid m)) (h : t.rigidDepth ≤ xs.length) : Rigid m :=
  match t with
  | .bot => .bot
  | .top => .top
  | .head v args => (env v).apply (args.runRigid env ++ xs.map Rigid.toBohm)
  | .join a b => .join
      (a.runRigidDepth env xs ((Nat.le_max_left _ _).trans h))
      (b.runRigidDepth env xs ((Nat.le_max_right _ _).trans h))
  | .lam b => match xs with
      | [] => False.elim (by change b.rigidDepth + 1 ≤ 0 at h; omega)
      | x :: rest => b.runRigidDepth (Fin.cases x env) rest (by
          change b.rigidDepth + 1 ≤ rest.length + 1 at h; omega)
  | .kon b => match xs with
      | [] => .kon (b.runRigidDepth env [] (by
          change (if b.rigidDepth = 0 then 0 else b.rigidDepth + 1) ≤ 0 at h
          split at h
          · simpa only [List.length_nil] using Nat.le_of_eq (by assumption)
          · omega))
      | _ :: rest => b.runRigidDepth env rest (by
          change (if b.rigidDepth = 0 then 0 else b.rigidDepth + 1) ≤ rest.length + 1 at h
          split at h
          · have he : b.rigidDepth = 0 := by assumption
            simpa only [he] using Nat.zero_le rest.length
          · omega)

theorem Bohm.toBohm_runRigidDepth {n m : Nat} (env : Fin n → Rigid m)
    (t : Bohm n) (xs : List (Rigid m)) (h : t.rigidDepth ≤ xs.length) :
    (t.runRigidDepth env xs h).toBohm = t.runRigid env xs := by
  cases t with
  | bot | top | head => rfl
  | join a b =>
    exact congrArg₂ Bohm.join
      (Bohm.toBohm_runRigidDepth env a xs ((Nat.le_max_left _ _).trans h))
      (Bohm.toBohm_runRigidDepth env b xs ((Nat.le_max_right _ _).trans h))
  | lam b =>
    cases xs with
    | nil => change b.rigidDepth + 1 ≤ 0 at h; omega
    | cons x xs =>
      exact Bohm.toBohm_runRigidDepth (Fin.cases x env) b xs (by
        change b.rigidDepth + 1 ≤ xs.length + 1 at h; omega)
  | kon b =>
    cases xs with
    | nil =>
      have hb : b.rigidDepth ≤ 0 := by
        change (if b.rigidDepth = 0 then 0 else b.rigidDepth + 1) ≤ 0 at h
        split at h <;> omega
      exact congrArg Bohm.kon (Bohm.toBohm_runRigidDepth env b [] hb)
    | cons x xs =>
      have hb : b.rigidDepth ≤ xs.length := by
        change (if b.rigidDepth = 0 then 0 else b.rigidDepth + 1) ≤ xs.length + 1 at h
        split at h <;> omega
      exact Bohm.toBohm_runRigidDepth env b xs hb

theorem Bohm.denote_runRigidDepth {n m : Nat} (t : Bohm n) (env : Fin n → Rigid m)
    (xs : List (Rigid m)) (h : t.rigidDepth ≤ xs.length) (target : Fin m → Behavior) :
    (t.runRigidDepth env xs h).denote target =
      Observation.Behavior.applyList (t.denote (fun i => (env i).denote target))
        (xs.map (Rigid.denote target)) := by
  change (t.runRigidDepth env xs h).toBohm.denote target = _
  rw [Bohm.toBohm_runRigidDepth, Bohm.denote_runRigid]

end Hstar
