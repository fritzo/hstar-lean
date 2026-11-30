module

public import Hstar.Bohm.Rigidity

/-! Explicit converging witnesses selecting an argument and probing it with BOT. -/

@[expose] public section

namespace Hstar

open Observation (Behavior)

/-- Position zero selects the first argument; preceding arguments are ignored. -/
def Bohm.killingWitness : Nat → Nat → Bohm 0
  | 0, width => .lam (.head 0 (BohmArgs.ofList (List.replicate width .bot)))
  | position + 1, width => .kon (killingWitness position width)

theorem Bohm.killingWitness_topFree (position width : Nat) :
    (Bohm.killingWitness position width).topFree = true := by
  induction position with
  | zero =>
    change (BohmArgs.ofList (List.replicate width (Bohm.bot : Bohm 1))).topFree = true
    induction width with
    | zero => rfl
    | succ width ih =>
      simpa only [List.replicate_succ, BohmArgs.ofList, BohmArgs.topFree,
        Bohm.topFree, Bool.true_and] using ih
  | succ position ih => exact ih

theorem Bohm.killingWitness_apply_zero (width : Nat) (x : Behavior) :
    Observation.Behavior.app ((Bohm.killingWitness 0 width).denote Fin.elim0) x =
      Observation.Behavior.applyList x (List.replicate width ⊥) := by
  rw [Bohm.killingWitness, Bohm.denote_lam_apply, Bohm.denote_head_list]
  simp only [Fin.cases_zero, List.map_replicate, Bohm.denote_bot]

theorem Bohm.killingWitness_ne_bot (position width : Nat) :
    (Bohm.killingWitness position width).denote Fin.elim0 ≠ ⊥ := by
  induction position with
  | zero =>
    intro h
    have hh := congrArg (fun f => Observation.Behavior.app f ⊤) h
    rw [Bohm.killingWitness_apply_zero, Observation.Behavior.applyList_top,
      Observation.Behavior.bot_apply] at hh
    exact top_ne_bot hh
  | succ position ih =>
    intro h
    apply ih
    have hh := congrArg (fun f => Observation.Behavior.app f ⊤) h
    simpa only [Bohm.killingWitness, Bohm.denote_kon_apply,
      Observation.Behavior.bot_apply] using hh

theorem Bohm.killingWitness_applyList (position width : Nat) (xs : List Behavior)
    (x : Behavior) (hx : xs[position]? = some x) :
    Observation.Behavior.applyList
      ((Bohm.killingWitness position width).denote Fin.elim0) xs =
    Observation.Behavior.applyList
      (Observation.Behavior.applyList x (List.replicate width ⊥)) (xs.drop (position + 1)) := by
  induction position generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      have hy : y = x := by simpa using hx
      subst y
      rw [Observation.Behavior.applyList, Bohm.killingWitness_apply_zero]
      rfl
  | succ position ih =>
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      change ys[position]? = some x at hx
      rw [Observation.Behavior.applyList, Bohm.killingWitness, Bohm.denote_kon_apply,
        ih ys hx]
      rfl

end Hstar
