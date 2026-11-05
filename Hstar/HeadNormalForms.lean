module

public import Hstar.RigidifyingHeads
import Hstar.BohmStrictness

/-!
# Structural normalization with a BOT-controlled head

Free variables may denote a rigid tree or one fixed rigidifying head.
The width bounds the original source tree, independently of the size of
that head's descriptor. Recursive BOT probes follow proper source subtrees.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def headEnv {width n m : Nat} (head : RigidifyingHead width m)
    (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) : Fin n → Behavior :=
  fun i => match env i with
    | some v => v.denote target
    | none => head.denote target

def headLift {n m : Nat} (env : Fin n → Option (Rigid m)) :
    Fin (n + 1) → Option (Rigid (m + 1)) :=
  Fin.cases (some (.head 0 [])) (fun i => (env i).map (Rigid.rename Fin.succ))

theorem headEnv_cons {width n m : Nat} (head : RigidifyingHead width m)
    (x : Rigid m) (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) :
    headEnv head (Fin.cases (some x) env) target =
      Fin.cases (x.denote target) (headEnv head env target) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem headEnv_lift {width n m : Nat} (head : RigidifyingHead width m)
    (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) (x : Behavior) :
    headEnv (head.rename Fin.succ) (headLift env) (Fin.cases x target) =
      Fin.cases x (headEnv head env target) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Rigid.denote_head 0 [] _
  · cases hj : env j with
    | some v =>
      simp only [headEnv, headLift, Fin.cases_succ, hj, Option.map]
      exact Rigid.denote_rename v Fin.succ (Fin.cases x target)
    | none =>
      simp only [headEnv, headLift, Fin.cases_succ, hj, Option.map]
      exact RigidifyingHead.denote_rename Fin.succ head (Fin.cases x target)

mutual

def Bohm.headNormal {n m : Nat} (t : Bohm n)
    (width : Nat)
    (h : t.weight < width) (head : RigidifyingHead width m)
    (env : Fin n → Option (Rigid m)) (xs : List (Rigid m)) : Bohm m :=
  match t with
  | .bot => .bot
  | .top => .top
  | .join a b => .join
      (a.headNormal width (by change a.weight + b.weight + 1 < width at h; omega) head env xs)
      (b.headNormal width (by change a.weight + b.weight + 1 < width at h; omega) head env xs)
  | .lam b => match xs with
      | [] => .lam (b.headNormal width
          (by change b.weight + 1 < width at h; omega) (head.rename Fin.succ) (headLift env) [])
      | x :: rest => b.headNormal width
          (by change b.weight + 1 < width at h; omega) head (Fin.cases (some x) env) rest
  | .kon b => match xs with
      | [] => .kon (b.headNormal width
          (by change b.weight + 1 < width at h; omega) head env [])
      | _ :: rest => b.headNormal width
          (by change b.weight + 1 < width at h; omega) head env rest
  | .head v args =>
    have hc : args.weight < width := by change args.weight + 1 < width at h; omega
    match env v with
    | some f =>
      (f.apply (args.headArgs width hc head env ++ xs.map Rigid.toBohm)).toBohm
    | none => match args with
      | .nil => match xs with
          | [] => head.normal
          | x :: rest =>
            ((head.action (x.apply (List.replicate width .bot))).apply
              (rest.map Rigid.toBohm)).toBohm
      | .cons b bs =>
          have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          let core := b.headRoot width hb head env (List.replicate width .bot)
            (by simpa only [List.length_replicate] using b.rootBinders_le_weight.trans_lt hb)
          ((head.action core).apply
            (bs.headArgs width ht head env ++ xs.map Rigid.toBohm)).toBohm

def Bohm.headRoot {n m : Nat} (t : Bohm n)
    (width : Nat)
    (h : t.weight < width) (head : RigidifyingHead width m)
    (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (hx : t.rootBinders < xs.length) : Rigid m :=
  match t with
  | .bot => .bot
  | .top => .top
  | .join a b => .join
      (a.headRoot width (by change a.weight + b.weight + 1 < width at h; omega) head env xs
        ((Nat.le_max_left _ _).trans_lt hx))
      (b.headRoot width (by change a.weight + b.weight + 1 < width at h; omega) head env xs
        ((Nat.le_max_right _ _).trans_lt hx))
  | .lam b => match xs with
      | [] => False.elim (by change b.rootBinders + 1 < 0 at hx; omega)
      | x :: rest => b.headRoot width
          (by change b.weight + 1 < width at h; omega) head (Fin.cases (some x) env) rest
          (by change b.rootBinders + 1 < rest.length + 1 at hx; omega)
  | .kon b => match xs with
      | [] => False.elim (by change b.rootBinders + 1 < 0 at hx; omega)
      | _ :: rest => b.headRoot width
          (by change b.weight + 1 < width at h; omega) head env rest
          (by change b.rootBinders + 1 < rest.length + 1 at hx; omega)
  | .head v args =>
    have hc : args.weight < width := by change args.weight + 1 < width at h; omega
    match env v with
    | some f => f.apply (args.headArgs width hc head env ++ xs.map Rigid.toBohm)
    | none => match args with
      | .nil => match xs with
          | [] => False.elim (by change 0 < 0 at hx; omega)
          | x :: rest =>
            (head.action (x.apply (List.replicate width .bot))).apply
              (rest.map Rigid.toBohm)
      | .cons b bs =>
          have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
          let core := b.headRoot width hb head env (List.replicate width .bot)
            (by simpa only [List.length_replicate] using b.rootBinders_le_weight.trans_lt hb)
          (head.action core).apply
            (bs.headArgs width ht head env ++ xs.map Rigid.toBohm)

def BohmArgs.headArgs (width : Nat)
    {n m : Nat} (args : BohmArgs n) (h : args.weight < width) (head : RigidifyingHead width m)
    (env : Fin n → Option (Rigid m)) : List (Bohm m) :=
  match args with
  | .nil => []
  | .cons b bs => b.headNormal width
      (by change b.weight + bs.weight + 1 < width at h; omega) head env [] ::
      bs.headArgs width (by change b.weight + bs.weight + 1 < width at h; omega) head env

end

theorem Bohm.toBohm_headRoot (width : Nat) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (head : RigidifyingHead width m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (hx : t.rootBinders < xs.length) :
    (t.headRoot width h head env xs hx).toBohm =
      t.headNormal width h head env xs := by
  cases t with
  | bot | top => rfl
  | join a b =>
    exact congrArg₂ Bohm.join
      (Bohm.toBohm_headRoot width a
        (by change a.weight + b.weight + 1 < width at h; omega) head env xs
        ((Nat.le_max_left _ _).trans_lt hx))
      (Bohm.toBohm_headRoot width b
        (by change a.weight + b.weight + 1 < width at h; omega) head env xs
        ((Nat.le_max_right _ _).trans_lt hx))
  | lam b =>
    cases xs with
    | nil => change b.rootBinders + 1 < 0 at hx; omega
    | cons x xs =>
      exact Bohm.toBohm_headRoot width b
        (by change b.weight + 1 < width at h; omega) head (Fin.cases (some x) env) xs
        (by change b.rootBinders + 1 < xs.length + 1 at hx; omega)
  | kon b =>
    cases xs with
    | nil => change b.rootBinders + 1 < 0 at hx; omega
    | cons x xs =>
      exact Bohm.toBohm_headRoot width b
        (by change b.weight + 1 < width at h; omega) head env xs
        (by change b.rootBinders + 1 < xs.length + 1 at hx; omega)
  | head v args =>
    unfold Bohm.headRoot Bohm.headNormal
    cases hv : env v with
    | some f => rfl
    | none =>
      cases args with
      | cons b bs => rfl
      | nil =>
        cases xs with
        | nil => change 0 < 0 at hx; omega
        | cons x xs => rfl

mutual

theorem Bohm.denote_headNormal (width : Nat) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (head : RigidifyingHead width m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (target : Fin m → Behavior) :
    (t.headNormal width h head env xs).denote target =
      Observation.Behavior.applyList (t.denote (headEnv head env target))
        (xs.map (Rigid.denote target)) := by
  cases t with
  | bot => simp only [Bohm.headNormal, Bohm.denote_bot, Observation.Behavior.applyList_bot]
  | top => simp only [Bohm.headNormal, Bohm.denote_top, Observation.Behavior.applyList_top]
  | join a b =>
    rw [Bohm.headNormal, Bohm.denote_join,
      Bohm.denote_headNormal width a (by change a.weight + b.weight + 1 < width at h; omega)
        head env xs target,
      Bohm.denote_headNormal width b (by change a.weight + b.weight + 1 < width at h; omega)
        head env xs target, Bohm.denote_join, Observation.Behavior.applyList_sup]
  | kon b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      change (Bohm.kon (b.headNormal width hb head env [])).denote target = (Bohm.kon b).denote _
      apply Observation.Behavior.ext
      intro x
      rw [Bohm.denote_kon_apply, Bohm.denote_kon_apply]
      exact Bohm.denote_headNormal width b hb head env [] target
    | cons x xs =>
      change (b.headNormal width hb head env xs).denote target =
        Observation.Behavior.applyList (Observation.Behavior.app ((Bohm.kon b).denote _) (x.denote target)) _
      rw [Bohm.denote_kon_apply]
      exact Bohm.denote_headNormal width b hb head env xs target
  | lam b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      change (Bohm.lam (b.headNormal width hb (head.rename Fin.succ) (headLift env) [])).denote target =
        (Bohm.lam b).denote _
      apply Observation.Behavior.ext
      intro x
      rw [Bohm.denote_lam_apply, Bohm.denote_lam_apply,
        Bohm.denote_headNormal width b hb (head.rename Fin.succ) (headLift env) []
          (Fin.cases x target)]
      simp only [List.map_nil, Observation.Behavior.applyList]
      rw [headEnv_lift]
    | cons x xs =>
      change (b.headNormal width hb head (Fin.cases (some x) env) xs).denote target =
        Observation.Behavior.applyList (Observation.Behavior.app ((Bohm.lam b).denote _) (x.denote target)) _
      rw [Bohm.denote_lam_apply,
        Bohm.denote_headNormal width b hb head (Fin.cases (some x) env) xs target,
        headEnv_cons]
  | head v args =>
    have hc : args.weight < width := by change args.weight + 1 < width at h; omega
    unfold Bohm.headNormal
    cases hv : env v with
    | some f =>
      change (f.apply (args.headArgs width hc head env ++ xs.map Rigid.toBohm)).denote target = _
      rw [Rigid.denote_apply, List.map_append,
        BohmArgs.denote_headArgs width args hc head env target,
        Rigid.map_denote_toBohm, Bohm.denote_head_values, Observation.Behavior.applyList_append]
      simp only [headEnv, hv]
    | none =>
      cases args with
      | nil =>
        cases xs with
        | nil =>
          simp only [Bohm.denote_head_values, BohmArgs.values,
            List.map_nil, Observation.Behavior.applyList, headEnv, hv]
          exact RigidifyingHead.denote_normal head target
        | cons x xs =>
          have ha : (x.apply (List.replicate width .bot)).denote target =
              Observation.Behavior.applyList (x.denote target) (List.replicate width ⊥) := by
            rw [Rigid.denote_apply]
            simp only [List.map_replicate, Bohm.denote_bot]
          change ((head.action (x.apply (List.replicate width .bot))).apply
              (xs.map Rigid.toBohm)).denote target = _
          rw [Rigid.denote_apply, Rigid.map_denote_toBohm,
            RigidifyingHead.action_apply head _ target _ ha, Bohm.denote_head_values]
          simp only [headEnv, hv, BohmArgs.values, List.map_cons, Observation.Behavior.applyList]
      | cons b bs =>
        have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
        have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at hc; omega
        have hroot : b.rootBinders < (List.replicate width (Rigid.bot : Rigid m)).length := by
          simpa only [List.length_replicate] using b.rootBinders_le_weight.trans_lt hb
        let core := b.headRoot width hb head env (List.replicate width .bot) hroot
        have ha : core.denote target =
            Observation.Behavior.applyList (b.denote (headEnv head env target)) (List.replicate width ⊥) := by
          change (b.headRoot width hb head env (List.replicate width .bot) hroot).toBohm.denote target = _
          rw [Bohm.toBohm_headRoot,
            Bohm.denote_headNormal width b hb head env (List.replicate width .bot) target]
          simp only [List.map_replicate, Rigid.denote, Rigid.toBohm, Bohm.denote_bot]
        change ((head.action core).apply
            (bs.headArgs width ht head env ++ xs.map Rigid.toBohm)).denote target = _
        rw [Rigid.denote_apply, List.map_append,
          BohmArgs.denote_headArgs width bs ht head env target, Rigid.map_denote_toBohm,
          RigidifyingHead.action_apply head core target _ ha, Bohm.denote_head_values]
        simp only [headEnv, hv, BohmArgs.values, Observation.Behavior.applyList_append,
          Observation.Behavior.applyList]

theorem BohmArgs.denote_headArgs (width : Nat) {n m : Nat} (args : BohmArgs n) (h : args.weight < width)
    (head : RigidifyingHead width m) (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) :
    (args.headArgs width h head env).map (Bohm.denote target) =
      args.values (headEnv head env target) := by
  cases args with
  | nil => rfl
  | cons b bs =>
    have hb : b.weight < width := by change b.weight + bs.weight + 1 < width at h; omega
    have ht : bs.weight < width := by change b.weight + bs.weight + 1 < width at h; omega
    exact congrArg₂ List.cons
      (Bohm.denote_headNormal width b hb head env [] target)
      (BohmArgs.denote_headArgs width bs ht head env target)

end

/-- Generated ignored binders do not increase the active prefix. This
bound is independent of the size of the returned normal tree. -/
theorem Bohm.rigidDepth_headNormal (width : Nat) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (head : RigidifyingHead width m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m)) :
    (t.headNormal width h head env xs).rigidDepth ≤ t.rootBinders + 1 := by
  cases t with
  | bot | top => simp only [Bohm.headNormal, Bohm.rigidDepth, Bohm.rootBinders]; omega
  | join a b =>
    exact max_le
      ((Bohm.rigidDepth_headNormal width a
        (by change a.weight + b.weight + 1 < width at h; omega) head env xs).trans
        (Nat.add_le_add_right (Nat.le_max_left _ _) 1))
      ((Bohm.rigidDepth_headNormal width b
        (by change a.weight + b.weight + 1 < width at h; omega) head env xs).trans
        (Nat.add_le_add_right (Nat.le_max_right _ _) 1))
  | lam b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      have hi := Bohm.rigidDepth_headNormal width b hb (head.rename Fin.succ) (headLift env) []
      change (b.headNormal width hb (head.rename Fin.succ) (headLift env) []).rigidDepth + 1 ≤ _
      change _ ≤ b.rootBinders + 1 + 1
      omega
    | cons x xs =>
      have hi := Bohm.rigidDepth_headNormal width b hb head (Fin.cases (some x) env) xs
      exact hi.trans (Nat.le_succ _)
  | kon b =>
    have hb : b.weight < width := by change b.weight + 1 < width at h; omega
    cases xs with
    | nil =>
      have hi := Bohm.rigidDepth_headNormal width b hb head env []
      change (if (b.headNormal width hb head env []).rigidDepth = 0 then 0
        else (b.headNormal width hb head env []).rigidDepth + 1) ≤ b.rootBinders + 1 + 1
      split <;> omega
    | cons x xs =>
      have hi := Bohm.rigidDepth_headNormal width b hb head env xs
      exact hi.trans (Nat.le_succ _)
  | head v args =>
    change _ ≤ 0 + 1
    unfold Bohm.headNormal
    cases hv : env v with
    | some f => rw [Rigid.rigidDepth_toBohm]; omega
    | none =>
      cases args with
      | cons b bs => rw [Rigid.rigidDepth_toBohm]; omega
      | nil =>
        cases xs with
        | nil => rw [RigidifyingHead.rigidDepth_normal]
        | cons x xs => rw [Rigid.rigidDepth_toBohm]; omega

end Hstar
