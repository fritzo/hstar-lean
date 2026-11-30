module

import Hstar.Church.TreeRepair
public import Hstar.Church.NumeralCast
import Hstar.Semi

/-! Typed output coverage at two smaller types obtained from the Church type. -/

@[expose] public section

namespace Hstar.ChurchNumeral

open Observation (Behavior Code)
open Observation.Behavior

/-- At α → α the hereditary cast is SEMI, with three finite typed outputs. -/
theorem endo_typedOutputCover : Hereditary.TypedOutputCover endo := by
  intro f
  rw [endo_raw_eq_semi, rawSemi_eq_semiCandidate]
  obtain h | h | h := semiCandidate_range f
  · rw [h, ← denote_bottom]
    exact Hereditary.typedCover_typed (.bot Fin.elim0 endo)
  · rw [h, ← LambdaKappa.identity_denote]
    exact Hereditary.typedCover_typed (.lam (.var (Fin.cases atom Fin.elim0) 0))
  · rw [h, ← denote_top]
    exact Hereditary.typedCover_typed (.top Fin.elim0 endo)

private def liftResult (f : Behavior) : Behavior :=
  Algebra.comp (Algebra.denote .k) f

private theorem liftResult_apply (f h x : Behavior) : app (app (liftResult f) h) x = app f h := by
  rw [liftResult, Behavior.comp_apply, Behavior.k_apply]

private theorem raw_liftResult (f h x : Behavior) :
    app (app (app raw (liftResult f)) h) x =
      app (app (Hereditary.raw (.arrow endo atom)) f) h := by
  have he (r s : Behavior) :
      app (app (app (Hereditary.action typeCode r s).1 (liftResult f)) h) x =
        app (app (Hereditary.action (.arrow endo atom) r s).1 f) h := by
    change app (app (app (Hereditary.action (.arrow endo endo) r s).1 (liftResult f)) h) x = _
    rw [Hereditary.action_retract_apply, Hereditary.action_retract_apply]
    change app (app (Hereditary.action (.arrow atom atom) r s).1 _) _ = _
    rw [Hereditary.action_retract_apply, liftResult_apply]
  apply le_antisymm
  · change applyList (app (Hereditary.raw typeCode) (liftResult f)) [h, x] ≤ _
    apply (Hereditary.raw_head_le_iff _ _ _ _).mpr
    intro r s hadm
    change app (app (app (Hereditary.action typeCode r s).1 (liftResult f)) h) x ≤ _
    rw [he]
    exact (Hereditary.raw_head_le_iff (.arrow endo atom) f _ [h]).mp le_rfl r s hadm
  · change applyList (app (Hereditary.raw (.arrow endo atom)) f) [h] ≤ _
    apply (Hereditary.raw_head_le_iff _ _ _ _).mpr
    intro r s hadm
    change app (app (Hereditary.action (.arrow endo atom) r s).1 f) h ≤ _
    rw [← he r s]
    exact (Hereditary.raw_head_le_iff typeCode (liftResult f) _ [h, x]).mp le_rfl r s hadm

private def specializeTerm : LambdaKappa 0 :=
  .lam (.lam (.app (.app (.var 1) (.var 0)) .bot))

private theorem specializeResult_typed {t : LambdaKappa 0} (h : t.HasType Fin.elim0 typeCode) :
    (specializeTerm.app t).HasType Fin.elim0 (.arrow endo atom) := by
  let Γ : Fin 2 → Hereditary.TypeCode := Fin.cases endo (Fin.cases typeCode Fin.elim0)
  exact .app (.lam (.lam (.app (.app (.var Γ 1) (.var Γ 0)) (.bot Γ atom)))) h

private theorem specialize_apply (v h : Behavior) :
    app (app (specializeTerm.denote Fin.elim0) v) h = app (app v h) ⊥ := by
  unfold specializeTerm
  rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
  change app (app v h) (Algebra.denote .bottom) = _
  rw [denote_bottom]

/-- A Church witness for λh x. f h gives a typed witness at (α → α) → α
by supplying BOT as the unused base argument. -/
theorem iterator_to_atom_typedOutputCover : Hereditary.TypedOutputCover (.arrow endo atom) := by
  intro f c hc
  let specialize := specializeTerm.denote Fin.elim0
  let d := c.compose (.appRight (Code.ofTerm specializeTerm.compile) .hole)
  have hd (v : Behavior) : d.act v = c.act (app specialize v) := by
    clear hc
    induction c with
    | hole =>
      change app (ofCode (.ofTerm specializeTerm.compile)) v = app specialize v
      rw [← denote_eq, LambdaKappa.denote_compile]
    | appLeft c x ih =>
      change app ((c.compose _).act v) (ofCode x) = app (c.act (app specialize v)) (ofCode x)
      rw [ih]
    | appRight x c ih =>
      change app (ofCode x) ((c.compose _).act v) = app (ofCode x) (c.act (app specialize v))
      rw [ih]
  have he : app specialize (app (Hereditary.raw typeCode) (liftResult f)) =
      app (Hereditary.raw (.arrow endo atom)) f := by
    apply ext
    intro h
    exact (specialize_apply _ h).trans (raw_liftResult f h ⊥)
  obtain ⟨t, ht, hl, ho⟩ := typedOutputCover (liftResult f) d (by rwa [hd, he])
  have ht' : (specializeTerm.app t).denote Fin.elim0 = app specialize (t.denote Fin.elim0) := rfl
  refine ⟨specializeTerm.app t, specializeResult_typed ht, ?_, ?_⟩
  · rw [ht', ← he]
    exact app_mono le_rfl hl
  · rwa [ht', ← hd]

/-- The identity input at `((α → α) → α) → α` is a cross-type
projection. One exact pair rejects it with TOP. -/
theorem higher_iterator_raw_identity_top :
    app (Hereditary.raw (.arrow (.arrow endo atom) atom)) (Algebra.denote .identity) = ⊤ := by
  obtain ⟨ρ, _, he, hc⟩ := typeClash_atom_arrow (α := Unit) () endo atom
  let r := (ρ ()).1
  let s := (ρ ()).2
  let ty : Hereditary.TypeCode := .arrow (.arrow endo atom) atom
  have h := Hereditary.transport_le_raw ty (r := r) (s := s) (he ()).le (Algebra.denote .identity)
  apply _root_.le_top.antisymm
  refine le_trans ?_ h
  apply le_of_app_le
  intro x
  change app ⊤ x ≤ app (app (Hereditary.action (.arrow (.arrow endo atom) atom) r s).1
    (Algebra.denote .identity)) x
  rw [top_apply, Hereditary.action_retract_apply, Behavior.identity_apply]
  have ha : (fun _ : Unit => (r, s)) = ρ := by
    funext i
    cases i
    exact Prod.eta _
  change ⊤ ≤ app (probePair (fun _ : Unit => (r, s)) atom).1
    (app (probePair (fun _ : Unit => (r, s)) (.arrow endo atom)).2 x)
  rw [ha]
  have hx := congrArg (fun v : Behavior => app v x) hc
  rw [Behavior.comp_apply, top_apply] at hx
  exact hx.ge

end Hstar.ChurchNumeral
