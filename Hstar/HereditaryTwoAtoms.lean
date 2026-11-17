module

import Hstar.AApplications
public import Hstar.ADefinable
public import Hstar.TypeClosure
public import Hstar.TypedCallbacks
import Hstar.HereditaryCasts

/-! Two independently bound atoms in a finite hereditary cast. -/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

def twoPairEnv (r s u v : Behavior) (i : Bool) : PairData :=
  if i then (u, v) else (r, s)

def twoActionExpr : ProbeType Bool → Expr (Fin 4) × Expr (Fin 4)
  | .atom false => (.var 3, .var 2)
  | .atom true => (.var 1, .var 0)
  | .arrow a b =>
    let pa := twoActionExpr a
    let pb := twoActionExpr b
    (.app (.app (.const .typeArrow) pa.2) pb.1,
     .app (.app (.const .typeArrow) pa.1) pb.2)

def twoInner (t : ProbeType Bool) : Expr (Fin 2) :=
  .app (.const .aConstructor) (twoActionExpr t).1.bindFin.bindFin

def twoRawTerm (t : ProbeType Bool) : Term :=
  .app .aConstructor (Expr.closeFin (twoInner t).bindFin.bindFin)

def twoRaw (t : ProbeType Bool) : Behavior := Algebra.denote (twoRawTerm t)

private theorem eval_twoActionExpr (t : ProbeType Bool) (r s u v : Behavior) :
    let env := Fin.cases v (Fin.cases u (pairEnv r s))
    let ρ := twoPairEnv r s u v
    Algebra.eval env (twoActionExpr t).1 = (probePair ρ t).1 ∧
      Algebra.eval env (twoActionExpr t).2 = (probePair ρ t).2 := by
  dsimp only
  induction t with
  | atom i => cases i <;> exact ⟨rfl, rfl⟩
  | arrow a b ha hb =>
    simp only [twoActionExpr, Algebra.eval, ha.1, ha.2, hb.1, hb.2]
    constructor <;> apply ext <;> intro f <;> apply ext <;> intro x
    · change app (app (TypeConstruction.arrow (probePair _ a).2 (probePair _ b).1) f) x = _
      rw [TypeConstruction.arrow_apply, probe_retract_at]
    · change app (app (TypeConstruction.arrow (probePair _ a).1 (probePair _ b).2) f) x = _
      rw [TypeConstruction.arrow_apply, probe_section_at]

theorem twoRaw_le_iff (t : ProbeType Bool) (f z : Behavior) :
    app (twoRaw t) f ≤ z ↔
      ∀ ρ : Bool → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
        app (probePair ρ t).1 f ≤ z := by
  have step : app (twoRaw t) f ≤ z ↔
      ∀ r s u v : Behavior, Algebra.Admissible r s → Algebra.Admissible u v →
        app (probePair (twoPairEnv r s u v) t).1 f ≤ z := by
    change applyList (app aConstructor (Algebra.denote (Expr.closeFin (twoInner t).bindFin.bindFin)))
      [f] ≤ z ↔ _
    rw [aConstructor_head_le_iff]
    have inner (r s : Behavior) :
        app (app (Algebra.denote (Expr.closeFin (twoInner t).bindFin.bindFin)) r) s =
          app aConstructor (Algebra.eval (pairEnv r s) (twoActionExpr t).1.bindFin.bindFin) := by
      simp only [twoInner, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
      rfl
    have transport (r s u v : Behavior) :
        app (app (Algebra.eval (pairEnv r s) (twoActionExpr t).1.bindFin.bindFin) u) v =
          (probePair (twoPairEnv r s u v) t).1 := by
      rw [Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]
      exact (eval_twoActionExpr t r s u v).1
    simp only [inner]
    constructor
    · intro h r s u v hrs huv
      have ht := (aConstructor_head_le_iff _ [f] z).mp (h r s hrs) u v huv
      simpa only [applyList, transport] using ht
    · intro h r s hrs
      apply (aConstructor_head_le_iff _ [f] z).mpr
      intro u v huv
      simpa only [applyList, transport] using h r s u v hrs huv
  rw [step]
  constructor
  · intro h ρ hρ
    have he : twoPairEnv (ρ false).1 (ρ false).2 (ρ true).1 (ρ true).2 = ρ := by
      funext i
      cases i <;> exact Prod.eta _
    rw [← he]
    exact h _ _ _ _ (hρ false) (hρ true)
  · intro h r s u v hrs huv
    apply h
    intro i
    cases i
    · exact hrs
    · exact huv

private theorem probePair_identity {α : Type} (t : ProbeType α) :
    probePair (fun _ => ((Algebra.denote .identity : Behavior), Algebra.denote .identity)) t =
      (Algebra.denote .identity, Algebra.denote .identity) := by
  induction t with
  | atom _ => rfl
  | arrow a b ha hb =>
    apply Prod.ext <;> apply ext <;> intro f <;> apply ext <;> intro x
    · rw [probe_retract_at, ha, hb]
      simp only [Behavior.identity_apply]
    · rw [probe_section_at, ha, hb]
      simp only [Behavior.identity_apply]

/-- Both quantified atoms can be instantiated independently, including under
nested binders and joins in the typed term. -/
theorem twoRaw_fixes_typed {t : LambdaKappa 0} {a : ProbeType Bool}
    (ht : t.HasType Fin.elim0 a) : app (twoRaw a) (t.denote Fin.elim0) = t.denote Fin.elim0 := by
  apply le_antisymm
  · apply (twoRaw_le_iff _ _ _).mpr
    intro ρ hρ
    exact (rel_probePair a ρ hρ).1 _ _
      (fundamentalWith ht (fun i => (ρ i).2) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
  · have h := (twoRaw_le_iff a (t.denote Fin.elim0) _).mp le_rfl
      (fun (_ : Bool) => (Algebra.denote .identity, Algebra.denote .identity))
      (fun _ => Algebra.admissible_identity)
    simpa only [probePair_identity, Behavior.identity_apply] using h

def secondArgument : LambdaKappa 0 := .lam (.lam (.var 0))

/-- A wrong atom is rejected even though the output is a bound variable
and the ordinary lambda spine has the correct arity. -/
theorem twoRaw_rejects_secondArgument :
    app (twoRaw (.arrow (.atom false) (.arrow (.atom true) (.atom false))))
      (secondArgument.denote Fin.elim0) = ⊤ := by
  let a : ProbeType Bool := .atom false
  let b : ProbeType Bool := .atom true
  let f := secondArgument.denote Fin.elim0
  obtain ⟨ρ, _, he, hc⟩ := typeClash_atoms (α := Bool) (i := false) (j := true) Bool.false_ne_true
  apply _root_.le_top.antisymm
  refine le_trans ?_ ((twoRaw_le_iff (.arrow a (.arrow b a)) f _).mp le_rfl ρ (fun i => (he i).le))
  apply le_of_app_le
  intro x
  apply le_of_app_le
  intro y
  change app (app ⊤ x) y ≤ app (app (app (probePair ρ (.arrow a (.arrow b a))).1 f) x) y
  rw [top_apply, top_apply, probe_retract_at, probe_retract_at]
  dsimp only [f, secondArgument]
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
  have hh := congrArg (fun v : Behavior => app v y) hc
  rw [Behavior.comp_apply, top_apply] at hh
  exact hh.ge

end Hstar.Hereditary
