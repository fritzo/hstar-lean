module

import Hstar.GenericABind.Relabel
import Hstar.GenericABind.ContextualLaws
public import Hstar.GenericABind.OpenUnitSteps
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.FullAdequacy
import Hstar.GenericABind.OpenUnitCases
import Hstar.GenericABind.OpenUnitInspect
import Hstar.GenericABind.UnitContext

/-! The open unit law `x ⊑ν s (r x)` for a live pair. The proof follows a
run of a closing program in which the variable is read as the identity.
Every marked identity call at the top level becomes a section head and
converges at once. A marked call inside an inspected operand is replaced by
`contextual_retract_wrap_spine`. Rejections and forwarding defects are
carried to the target by running their readbacks inside the inspection
frames. -/

@[expose] public section

namespace Hstar.GenericABind

/-- Every successful run of a source program is matched by the target. -/
theorem Exposes.openUnit (a : Nat) {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) : ExposesMotive a next t xs last h := by
  refine Exposes.rec
    (motive_1 := fun next t xs last h _ => ExposesMotive a next t xs last h)
    (motive_2 := fun next t name last _ => ForwardMotive a next t name last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro next args
    exact case_top a next args
  · intro next x args hbare
    exact case_atom a next x args hbare
  · intro _ _ _ _ _ _ _ ih
    exact case_app ih
  · intro _ _ _ _ _ _ _ ih
    exact case_codeApp ih
  · intro _ _ _ _ _ _ _ _ ih
    exact case_s ih
  · intro _ _ _ _ _ _ _ ih
    exact case_k ih
  · intro _ _ _ _ _ _ ih
    exact case_i ih
  · intro _ _ _ _ _ _ _ _ ih
    exact case_b ih
  · intro _ _ _ _ _ _ _ ih
    exact case_w ih
  · intro _ _ _ _ _ _ _ ih
    exact case_jLeft ih
  · intro _ _ _ _ _ _ _ ih
    exact case_jRight ih
  · intro _ _ _ _ _ _ _ ih
    exact case_joinLeft ih
  · intro _ _ _ _ _ _ _ ih
    exact case_joinRight ih
  · intro _ _ _ _ _ short _ ih
    exact case_etaCode short ih
  · intro next body x args last h _ ih t' xs' ht hxs hlt hls ha
    rcases hxs with _ | ⟨hx, hxs⟩
    rcases ht.lam_inv with ⟨b', rfl, hb⟩ | ⟨rfl, rfl⟩
    · cases hlt with
      | lam hlb => exact case_beta_plain hb hx hxs hlb hls.head hls.tail ha ih
    · exact case_beta_unit hx hxs hls.head hls.tail ha ih
  · intro next body last h run ih t' xs' ht hxs hlt _ ha
    cases hxs
    rcases ht.lam_inv with ⟨b', rfl, hb⟩ | ⟨rfl, rfl⟩
    · cases hlt with
      | lam hlb => exact case_lambda_plain hb hlb ha ih
    · change Exposes (next + 1) (.atom (.rigid next)) [] last h at run
      cases run with
      | atom _ => exact case_lambda_unit rfl
  · intro _ _ _ _ _ _ ih
    exact case_bind ih
  · intro _ _ _ _ _ _ sub hm ih
    exact case_mismatch sub hm ih
  · intro _ _ _ _ _ _ _ _ _ _ sub1 hlen sub2 ih1 ih2
    exact case_payload sub1 hlen sub2 ih1 ih2
  · intro _ _ _ _ _ _ _ _ _ _ _ _ sub1 hlen hf hn hbad ih1 ih2
    exact case_forwarding sub1 hlen hf hn ih1 ih2 hbad.advance
  · intro _ _ _ _ _ sub hbad ih
    exact case_bf_mismatch sub hbad ih
  · intro _ _ _ _ _ _ _ _ _ sub hat hlen harg hn hbad ih1 ih2
    exact case_bf_field sub hat hlen harg hn hbad.advance ih1 ih2

theorem Context.fill_marked {a n m : Nat} (c : Context n m) {x y : Expr n} (h : Marked a x y) :
    Marked a (c.fill x) (c.fill y) := by
  induction c with
  | hole => exact h
  | appLeft c z ih => exact .app ih (.refl a z)
  | appRight f c ih => exact .app (.refl a f) ih
  | joinLeft c z ih => exact .join ih (.refl a z)
  | joinRight f c ih => exact .join (.refl a f) ih
  | lam c ih => exact .lam ih
  | bind c ih => exact .bind ih

/-- Identity below the unit function of any live pair, in every closing
context. The context may itself mention the pair. -/
theorem contextual_identity_le_unit (a : Nat) : Less (Expr.lam (.var 0)) (unitFunction a) := by
  intro c hobs
  let P := c.fill (Expr.lam (.var 0))
  let P' := c.fill (unitFunction a)
  have hm : Marked a P P' := c.fill_marked .unit
  let N := max P.nameBound (a + 1)
  have hP : LiveAt N P := LiveAt.of_bound (Nat.le_max_left _ _)
  have ha : a < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_max_right _ _)
  obtain ⟨last, h, run⟩ := converges_rebase (LiveAt.of_bound le_rfl) hP hobs
  obtain ⟨last', h', run'⟩ := (run.openUnit a P' [] hm .nil hP (.nil _) ha).1
  exact converges_rebase (hm.live hP ha) (LiveAt.of_bound le_rfl) ⟨last', h', run'⟩

/-- The open unit law: inside the scope of a live pair, every variable lies
below the section of its retraction, in the contextual order with names. -/
theorem contextual_open_unit (a : Nat) :
    Less (n := 1) (.var 0) ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app (.var 0))) :=
  (contextual_open_unit_iff a).mpr (contextual_identity_le_unit a)

open Observation (Behavior)
open Observation.Behavior

/-- A closed function argument shared by every use of an open term. -/
private theorem contextual_callArgument {n : Nat} (c : Context n 0) (M : Expr n) (f : Expr 0)
    (u : Expr n) (hu : ∀ atoms env, u.denote atoms env =
      app (f.denote atoms Fin.elim0) (M.denote atoms env)) :
    let t : Expr (n + 1) := (Expr.var (Fin.last n)).app (M.rename Fin.castSucc)
    Less ((c.withArgument t).lam.app f) (c.fill u) ∧ Less (c.fill u) ((c.withArgument t).lam.app f) := by
  dsimp only
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_app, Expr.denote_lam_apply]
  have he : Fin.cases (motive := fun _ => Behavior) (f.denote atoms env) env =
      Fin.snoc (α := fun _ => Behavior) env (f.denote atoms env) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    change _ = Fin.snoc (α := fun _ => Behavior) env _ (Fin.last 0)
    rw [Fin.snoc_last]
    rfl
  rw [he]
  apply c.denote_withArgument
  intro env'
  rw [Expr.denote_app, Expr.denote_var, Fin.snoc_last, Expr.denote_rename, hu]
  have henv : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst henv
  congr 1
  congr 1
  funext i
  rw [Fin.snoc_castSucc]

/-- The unit law for an arbitrary open term. -/
theorem contextual_unit {n : Nat} (a : Nat) (M : Expr n) :
    Less M ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app M)) := by
  intro c hobs
  have hI := contextual_callArgument c M (.lam (.var 0)) M (by
    intro atoms env
    rw [show (Expr.lam (.var 0) : Expr 0).denote atoms Fin.elim0 = Algebra.denote .identity by
      apply Behavior.ext
      intro x
      rw [Expr.denote_lam_apply, Expr.denote_var, Fin.cases_zero, Behavior.identity_apply]]
    rw [Behavior.identity_apply])
  have hU := contextual_callArgument c M (unitFunction a)
    ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app M)) (by
    intro atoms env
    simp only [unitFunction, Expr.denote_app, Expr.denote_lam_apply, Expr.denote_atom,
      Expr.denote_var, Fin.cases_zero])
  exact hU.1.observes (((Less.refl _).app (contextual_identity_le_unit a)).observes (hI.2.observes hobs))

/-- The pointwise Galois insertion for open terms inside the scope of a
live pair. -/
theorem contextual_retraction_adjunction_open {n : Nat} (a : Nat) (m x : Expr n) :
    Less ((Expr.atom (.retract a)).app m) x ↔ Less m ((Expr.atom (.sec a)).app x) :=
  ⟨fun h => (contextual_unit a m).trans ((Less.refl _).app h), contextual_retraction_lower_bound⟩

/-- The retraction is the greatest lower bound of the section's upper
preimage, for open terms. -/
theorem retraction_infimum_open {n : Nat} (a : Nat) (m : Expr n) :
    (∀ x : Expr n, Less m ((Expr.atom (.sec a)).app x) → Less ((Expr.atom (.retract a)).app m) x) ∧
      ∀ y : Expr n, (∀ x : Expr n, Less m ((Expr.atom (.sec a)).app x) → Less y x) →
        Less y ((Expr.atom (.retract a)).app m) :=
  ⟨fun _ hx => contextual_retraction_lower_bound hx, fun _ hy => hy _ (contextual_unit a m)⟩

/-- The retraction is the greatest left inverse of the section, for open
terms. -/
theorem greatest_left_inverse_open {n : Nat} (a : Nat) (f : Expr n)
    (hf : ∀ x : Expr n, Less (f.app ((Expr.atom (.sec a)).app x)) x) (m : Expr n) :
    Less (f.app m) ((Expr.atom (.retract a)).app m) :=
  ((Less.refl f).app (contextual_unit a m)).trans (hf _)

end Hstar.GenericABind
