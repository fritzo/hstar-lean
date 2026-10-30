module

public import Hstar.WideMasks
public import Hstar.RigidDepth

/-!
# Finite descriptions of heads controlled by BOT probes

The descriptor may be an open normal tree with captured rigid values.
Its size is unrestricted: only the active prefix must fit the available
BOT probe. The head's action is an explicit operation on a rigid probe
result, and its finite normal form has one active outer lambda.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

structure RigidifyingHead (width m : Nat) where
  scope : Nat
  body : Bohm scope
  environment : Fin scope → Rigid m
  captured : List (Rigid m)
  bound : body.rigidDepth ≤ captured.length + width + 1

namespace RigidifyingHead

def denote {width m : Nat} (head : RigidifyingHead width m) (target : Fin m → Behavior) : Behavior :=
  Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
    (Observation.Behavior.applyList (head.body.denote (fun i => (head.environment i).denote target))
      (head.captured.map (Rigid.denote target)))

def rename {width m k : Nat} (ρ : Fin m → Fin k) (head : RigidifyingHead width m) :
    RigidifyingHead width k where
  scope := head.scope
  body := head.body
  environment := fun i => (head.environment i).rename ρ
  captured := head.captured.map (Rigid.rename ρ)
  bound := by simpa only [List.length_map] using head.bound

theorem denote_rename {width m k : Nat} (ρ : Fin m → Fin k) (head : RigidifyingHead width m)
    (target : Fin k → Behavior) :
    (head.rename ρ).denote target = head.denote (fun i => target (ρ i)) := by
  have he : (fun i => ((head.environment i).rename ρ).denote target) =
      (fun i => (head.environment i).denote (fun j => target (ρ j))) := by
    funext i
    exact Rigid.denote_rename _ _ _
  unfold denote rename
  rw [he]
  simp only [List.map_map, Function.comp_def, Rigid.denote_rename]

def core {width m : Nat} (head : RigidifyingHead width m) (arg : Rigid m) : Rigid m :=
  head.body.runRigidDepth head.environment
    (head.captured ++ Rigid.ignore width arg :: List.replicate width .bot) (by
      simpa only [List.length_append, List.length_cons, List.length_replicate, Nat.add_assoc,
        Nat.add_comm 1 width] using head.bound)

theorem denote_core {width m : Nat} (head : RigidifyingHead width m) (arg : Rigid m)
    (target : Fin m → Behavior) :
    (head.core arg).denote target =
      Observation.Behavior.applyList
        (Observation.Behavior.app
          (Observation.Behavior.applyList (head.body.denote (fun i => (head.environment i).denote target))
            (head.captured.map (Rigid.denote target)))
          ((Rigid.ignore width arg).denote target)) (List.replicate width ⊥) := by
  rw [core, Bohm.denote_runRigidDepth, List.map_append, Observation.Behavior.applyList_append]
  simp only [List.map_cons, List.map_replicate, Rigid.denote, Rigid.toBohm,
    Bohm.denote_bot, Observation.Behavior.applyList]

def action {width m : Nat} (head : RigidifyingHead width m) (arg : Rigid m) : Rigid m :=
  Rigid.ignore width (head.core arg)

theorem action_apply {width m : Nat} (head : RigidifyingHead width m) (arg : Rigid m)
    (target : Fin m → Behavior) (value : Behavior)
    (h : arg.denote target = Observation.Behavior.applyList value (List.replicate width ⊥)) :
    (head.action arg).denote target = Observation.Behavior.app (head.denote target) value := by
  rw [denote, EtaProjection.oneLayerMask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply, botMask_eq_ignore width value arg target h]
  exact (botMask_eq_ignore width _ _ target (head.denote_core arg target)).symm

def normal {width m : Nat} (head : RigidifyingHead width m) : Bohm m :=
  .lam (((head.rename Fin.succ).action (.head 0 (List.replicate width .bot))).toBohm)

theorem denote_normal {width m : Nat} (head : RigidifyingHead width m) (target : Fin m → Behavior) :
    head.normal.denote target = head.denote target := by
  apply Observation.Behavior.ext
  intro x
  rw [normal, Bohm.denote_lam_apply]
  change ((head.rename Fin.succ).action (.head 0 (List.replicate width .bot))).denote (Fin.cases x target) = _
  have hx : (Rigid.head 0 (List.replicate width (Bohm.bot : Bohm (m + 1)))).denote (Fin.cases x target) =
      Observation.Behavior.applyList x (List.replicate width ⊥) := by
    rw [Rigid.denote_head]
    simp only [Fin.cases_zero, List.map_replicate, Bohm.denote_bot]
  rw [action_apply _ _ _ x hx, denote_rename]
  rfl

theorem rigidDepth_normal {width m : Nat} (head : RigidifyingHead width m) :
    head.normal.rigidDepth = 1 := by
  simp only [normal, Bohm.rigidDepth, Rigid.rigidDepth_toBohm]

def ofNormal {width m : Nat} (t : Bohm m) (h : t.rigidDepth ≤ width + 1) : RigidifyingHead width m where
  scope := m
  body := t
  environment := fun i => .head i []
  captured := []
  bound := by simpa only [List.length_nil, Nat.zero_add] using h

theorem denote_ofNormal {width m : Nat} (t : Bohm m) (h : t.rigidDepth ≤ width + 1)
    (target : Fin m → Behavior) :
    (ofNormal t h).denote target =
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote (t.denote target) := by
  unfold denote ofNormal
  simp only [List.map_nil, Observation.Behavior.applyList]
  congr 2

def ofSection {width m : Nat} (sec : Bohm 0) (y : Rigid m)
    (h : sec.rootBinders ≤ width + 2) : RigidifyingHead width m where
  scope := 0
  body := sec
  environment := Fin.elim0
  captured := [y]
  bound := by
    have hc := sec.rigidDepth_le_rootBinders
    change sec.rigidDepth ≤ 1 + width + 1
    omega

theorem denote_ofSection {width m : Nat} (sec : Bohm 0) (y : Rigid m)
    (h : sec.rootBinders ≤ width + 2) (target : Fin m → Behavior) :
    (ofSection sec y h).denote target =
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
        (Observation.Behavior.app (sec.denote Fin.elim0) (y.denote target)) := by
  have he : (fun i : Fin 0 => (Fin.elim0 i : Rigid m).denote target) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  unfold denote ofSection
  rw [he]
  rfl

end RigidifyingHead
end Hstar
