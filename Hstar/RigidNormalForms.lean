module

public import Hstar.BohmRename
public import Hstar.NormalReadback
public import Mathlib.Data.Nat.Basic
import Hstar.BohmStrictness
import Hstar.EtaProjections
import Hstar.HeadReadback

/-!
# Normal substitution of arguments with a fixed free head

Rigid trees have only BOT, TOP, joins, ignored binders, and free head
variables at the root. Their arguments may be arbitrary finite normal
trees. Applying a rigid tree never substitutes into its arguments, so
normal substitution of rigid values terminates structurally in the source.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

inductive Rigid : Nat → Type where
  | bot {n : Nat} : Rigid n
  | top {n : Nat} : Rigid n
  | join {n : Nat} : Rigid n → Rigid n → Rigid n
  | kon {n : Nat} : Rigid n → Rigid n
  | head {n : Nat} : Fin n → List (Bohm n) → Rigid n

namespace Rigid

def toBohm {n : Nat} : Rigid n → Bohm n
  | .bot => .bot
  | .top => .top
  | .join a b => .join a.toBohm b.toBohm
  | .kon b => .kon b.toBohm
  | .head v xs => .head v (BohmArgs.ofList xs)

def denote {n : Nat} (env : Fin n → Behavior) (t : Rigid n) : Behavior := t.toBohm.denote env

theorem denote_head {n : Nat} (v : Fin n) (xs : List (Bohm n)) (env : Fin n → Behavior) :
    denote env (.head v xs) = Observation.Behavior.applyList (env v) (xs.map (Bohm.denote env)) :=
  Bohm.denote_head_list env v xs

def rename {n m : Nat} (ρ : Fin n → Fin m) : Rigid n → Rigid m
  | .bot => .bot
  | .top => .top
  | .join a b => .join (a.rename ρ) (b.rename ρ)
  | .kon b => .kon (b.rename ρ)
  | .head v xs => .head (ρ v) (xs.map (Bohm.rename ρ))

theorem denote_rename {n m : Nat} (t : Rigid n) (ρ : Fin n → Fin m) (env : Fin m → Behavior) :
    (t.rename ρ).denote env = t.denote (fun i => env (ρ i)) := by
  induction t with
  | bot | top => rfl
  | join a b ha hb => exact congrArg₂ (· ⊔ ·) ha hb
  | kon b hb =>
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app ((Bohm.kon (b.rename ρ).toBohm).denote env) x =
      Observation.Behavior.app ((Bohm.kon b.toBohm).denote _) x
    rw [Bohm.denote_kon_apply, Bohm.denote_kon_apply]
    exact hb
  | head v xs =>
    simp only [rename, denote_head, List.map_map, Function.comp_def, Bohm.denote_rename]

def apply {n : Nat} : Rigid n → List (Bohm n) → Rigid n
  | .bot, _ => .bot
  | .top, _ => .top
  | .join a b, xs => .join (a.apply xs) (b.apply xs)
  | .kon b, [] => .kon b
  | .kon b, _ :: xs => b.apply xs
  | .head v before, after => .head v (before ++ after)

theorem denote_apply {n : Nat} (t : Rigid n) (xs : List (Bohm n)) (env : Fin n → Behavior) :
    (t.apply xs).denote env =
      Observation.Behavior.applyList (t.denote env) (xs.map (Bohm.denote env)) := by
  induction t generalizing xs with
  | bot => simp only [apply, denote, toBohm, Bohm.denote_bot, Observation.Behavior.applyList_bot]
  | top => simp only [apply, denote, toBohm, Bohm.denote_top, Observation.Behavior.applyList_top]
  | join a b ha hb =>
    change (a.apply xs).denote env ⊔ (b.apply xs).denote env = _
    rw [ha, hb]
    exact (Observation.Behavior.applyList_sup _ _ _).symm
  | kon b hb =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change (b.apply xs).denote env =
        Observation.Behavior.applyList
          (Observation.Behavior.app ((Bohm.kon b.toBohm).denote env) (x.denote env)) _
      rw [Bohm.denote_kon_apply]
      exact hb xs
  | head v before =>
    simp only [apply, denote_head, List.map_append, Observation.Behavior.applyList_append]

end Rigid

def rigidLift {n m : Nat} (env : Fin n → Rigid m) : Fin (n + 1) → Rigid (m + 1) :=
  Fin.cases (.head 0 []) (fun i => (env i).rename Fin.succ)

mutual

def Bohm.runRigid {n m : Nat} (env : Fin n → Rigid m) : Bohm n → List (Rigid m) → Bohm m
  | .bot, _ => .bot
  | .top, _ => .top
  | .join a b, xs => .join (a.runRigid env xs) (b.runRigid env xs)
  | .lam b, [] => .lam (b.runRigid (rigidLift env) [])
  | .lam b, x :: xs => b.runRigid (Fin.cases x env) xs
  | .kon b, [] => .kon (b.runRigid env [])
  | .kon b, _ :: xs => b.runRigid env xs
  | .head v args, xs =>
    ((env v).apply (args.runRigid env ++ xs.map Rigid.toBohm)).toBohm

def BohmArgs.runRigid {n m : Nat} (env : Fin n → Rigid m) : BohmArgs n → List (Bohm m)
  | .nil => []
  | .cons b bs => b.runRigid env [] :: bs.runRigid env

end

mutual

theorem Bohm.denote_runRigid {n m : Nat} (t : Bohm n) (env : Fin n → Rigid m)
    (xs : List (Rigid m)) (target : Fin m → Behavior) :
    (t.runRigid env xs).denote target =
      Observation.Behavior.applyList (t.denote (fun i => (env i).denote target))
        (xs.map (Rigid.denote target)) := by
  cases t with
  | bot => simp only [Bohm.runRigid, Bohm.denote_bot, Observation.Behavior.applyList_bot]
  | top => simp only [Bohm.runRigid, Bohm.denote_top, Observation.Behavior.applyList_top]
  | join a b =>
    rw [Bohm.runRigid, Bohm.denote_join, Bohm.denote_runRigid a env xs target,
      Bohm.denote_runRigid b env xs target,
      Bohm.denote_join, Observation.Behavior.applyList_sup]
  | kon b =>
    cases xs with
    | nil =>
      change (Bohm.kon (b.runRigid env [])).denote target = (Bohm.kon b).denote _
      apply Observation.Behavior.ext
      intro x
      rw [Bohm.denote_kon_apply, Bohm.denote_kon_apply]
      exact Bohm.denote_runRigid b env [] target
    | cons x xs =>
      change (b.runRigid env xs).denote target =
        Observation.Behavior.applyList
          (Observation.Behavior.app ((Bohm.kon b).denote _) (x.denote target)) _
      rw [Bohm.denote_kon_apply]
      exact Bohm.denote_runRigid b env xs target
  | lam b =>
    cases xs with
    | cons x xs =>
      rw [Bohm.runRigid]
      change (b.runRigid (Fin.cases x env) xs).denote target =
        Observation.Behavior.applyList
          (Observation.Behavior.app ((Bohm.lam b).denote _) (x.denote target)) _
      rw [Bohm.denote_lam_apply, Bohm.denote_runRigid b (Fin.cases x env) xs target]
      congr 2
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    | nil =>
      change (Bohm.lam (b.runRigid (rigidLift env) [])).denote target = (Bohm.lam b).denote _
      apply Observation.Behavior.ext
      intro x
      rw [Bohm.denote_lam_apply, Bohm.denote_lam_apply,
        Bohm.denote_runRigid b (rigidLift env) [] (Fin.cases x target)]
      simp only [List.map_nil, Observation.Behavior.applyList]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Rigid.denote_head 0 [] _
      · exact Rigid.denote_rename (env j) Fin.succ (Fin.cases x target)
  | head v args =>
    change (((env v).apply (args.runRigid env ++ xs.map Rigid.toBohm)).denote target) = _
    rw [Rigid.denote_apply, List.map_append, BohmArgs.denote_runRigid,
      Bohm.denote_head_values, Observation.Behavior.applyList_append]
    simp only [List.map_map, Function.comp_def, Rigid.denote]
    rfl

theorem BohmArgs.denote_runRigid {n m : Nat} (args : BohmArgs n) (env : Fin n → Rigid m)
    (target : Fin m → Behavior) :
    (args.runRigid env).map (Bohm.denote target) =
      args.values (fun i => (env i).denote target) := by
  cases args with
  | nil => rfl
  | cons b bs =>
    exact congrArg₂ List.cons (Bohm.denote_runRigid b env [] target)
      (BohmArgs.denote_runRigid bs env target)

end

def Bohm.rootBinders {n : Nat} : Bohm n → Nat
  | .bot | .top | .head _ _ => 0
  | .join a b => max a.rootBinders b.rootBinders
  | .lam b | .kon b => b.rootBinders + 1

theorem Bohm.rootBinders_le_weight {n : Nat} (t : Bohm n) : t.rootBinders ≤ t.weight :=
  match t with
  | .bot | .top | .head _ _ => Nat.zero_le _
  | .join a b => by
    have ha := Bohm.rootBinders_le_weight a
    have hb := Bohm.rootBinders_le_weight b
    exact max_le (by change a.rootBinders ≤ a.weight + b.weight + 1; omega)
      (by change b.rootBinders ≤ a.weight + b.weight + 1; omega)
  | .lam b | .kon b => Nat.add_le_add_right (Bohm.rootBinders_le_weight b) 1

/-- Consuming all original root binders leaves a rigid head. New ignored
binders in the supplied values are retained as `Rigid.kon`. -/
def Bohm.runRigidRoot {n m : Nat} (env : Fin n → Rigid m)
    (t : Bohm n) (xs : List (Rigid m)) (h : t.rootBinders ≤ xs.length) : Rigid m :=
  match t with
  | .bot => .bot
  | .top => .top
  | .head v args => (env v).apply (args.runRigid env ++ xs.map Rigid.toBohm)
  | .join a b => .join
      (a.runRigidRoot env xs ((Nat.le_max_left _ _).trans h))
      (b.runRigidRoot env xs ((Nat.le_max_right _ _).trans h))
  | .lam b => match xs with
      | [] => False.elim (by change b.rootBinders + 1 ≤ 0 at h; omega)
      | x :: rest => b.runRigidRoot (Fin.cases x env) rest (by
          change b.rootBinders + 1 ≤ rest.length + 1 at h; omega)
  | .kon b => match xs with
      | [] => False.elim (by change b.rootBinders + 1 ≤ 0 at h; omega)
      | _ :: rest => b.runRigidRoot env rest (by
          change b.rootBinders + 1 ≤ rest.length + 1 at h; omega)

theorem Bohm.toBohm_runRigidRoot {n m : Nat} (env : Fin n → Rigid m)
    (t : Bohm n) (xs : List (Rigid m)) (h : t.rootBinders ≤ xs.length) :
    (t.runRigidRoot env xs h).toBohm = t.runRigid env xs := by
  cases t with
  | bot | top | head => rfl
  | join a b =>
    exact congrArg₂ Bohm.join
      (Bohm.toBohm_runRigidRoot env a xs ((Nat.le_max_left _ _).trans h))
      (Bohm.toBohm_runRigidRoot env b xs ((Nat.le_max_right _ _).trans h))
  | lam b =>
    cases xs with
    | nil => change b.rootBinders + 1 ≤ 0 at h; omega
    | cons x xs => exact Bohm.toBohm_runRigidRoot (Fin.cases x env) b xs (by
        change b.rootBinders + 1 ≤ xs.length + 1 at h; omega)
  | kon b =>
    cases xs with
    | nil => change b.rootBinders + 1 ≤ 0 at h; omega
    | cons x xs => exact Bohm.toBohm_runRigidRoot env b xs (by
        change b.rootBinders + 1 ≤ xs.length + 1 at h; omega)

theorem Bohm.denote_runRigidRoot {n m : Nat} (t : Bohm n) (env : Fin n → Rigid m)
    (xs : List (Rigid m)) (h : t.rootBinders ≤ xs.length) (target : Fin m → Behavior) :
    (t.runRigidRoot env xs h).denote target =
      Observation.Behavior.applyList (t.denote (fun i => (env i).denote target))
        (xs.map (Rigid.denote target)) := by
  change (t.runRigidRoot env xs h).toBohm.denote target = _
  rw [Bohm.toBohm_runRigidRoot, Bohm.denote_runRigid]

theorem Bohm.denote_runRigid_closed {m : Nat} (t : Bohm 0)
    (xs : List (Rigid m)) (target : Fin m → Behavior) :
    (t.runRigid Fin.elim0 xs).denote target =
      Observation.Behavior.applyList (t.denote Fin.elim0) (xs.map (Rigid.denote target)) := by
  have he : (fun i : Fin 0 => (Fin.elim0 i : Rigid m).denote target) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  simpa only [he] using t.denote_runRigid Fin.elim0 xs target

theorem Bohm.denote_runRigidRoot_closed {m : Nat} (t : Bohm 0)
    (xs : List (Rigid m)) (h : t.rootBinders ≤ xs.length) (target : Fin m → Behavior) :
    (t.runRigidRoot Fin.elim0 xs h).denote target =
      Observation.Behavior.applyList (t.denote Fin.elim0) (xs.map (Rigid.denote target)) := by
  change (t.runRigidRoot Fin.elim0 xs h).toBohm.denote target = _
  rw [Bohm.toBohm_runRigidRoot, Bohm.denote_runRigid_closed]

theorem Rigid.map_denote_toBohm {m : Nat} (xs : List (Rigid m)) (target : Fin m → Behavior) :
    (xs.map Rigid.toBohm).map (Bohm.denote target) = xs.map (Rigid.denote target) := by
  rw [List.map_map]
  rfl

end Hstar
