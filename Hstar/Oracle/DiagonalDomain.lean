module

public import Hstar.Oracle.DiagonalEquation
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.SamplingNucleus
import Hstar.Oracle.DiagonalSelectors

/-! # A certified carrier from arbitrary program parameters

The first parameter is an upper bound for the boxes of members.
It need not be their exact enumeration. Two unary conditions give
a carrier on which the second parameter is a certificate.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open Generation
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

def Domain (e s x : Completion) :=
  app box x ≤ e ∧ select e (app s x) = app box x

variable {D : Completion → Prop} {e s x y : Completion}

theorem row_le_select (h : app box y ≤ e) : row s x y ≤ select e (app s x) := by
  apply le_of_app_le
  intro f
  rw [row_at,select,tran_apply,guard_apply]
  refine le_trans ?_ (app_mono h le_rfl)
  rw [box_at,subs_apply]

open Samples.Deflation in
/-- Below x the selector masks compose by meet. Above or incomparable
to x the same probe supplies TOP on both sides. The callback therefore
identifies every value with its image under the diagonal mask. -/
theorem Domain.diagonal (h : Domain e s x) : app (app s x) x = I := by
  have r := (row_le_select (s := s) (x := x) h.1).trans_eq h.2
  have d : app (app s x) x ≤ I := by
    apply le_of_app_le
    intro u
    have a := app_mono r (le_refl (app K u))
    rw [row_at,box_at,k_apply] at a
    rwa [identity_apply]
  apply ext_app
  intro u
  let f (v : Completion) := app K v ⊔ annihilator x
  have run (v : Completion) : app e (app (app S (app s x)) (f v)) = v := by
    have a := congrArg (fun z => app z (f v)) h.2
    simp only [select,tran_apply,guard_apply,box_at,f,sup_app,k_apply,
      annihilator_apply_of_le le_rfl,sup_eq_left.mpr (embed_bot_le _)] at a
    exact a
  rw [identity_apply,← run (app (app (app s x) x) u)]
  conv_rhs => rw [← run u]
  apply congrArg
  apply ext_app
  intro z
  simp only [subs_apply,f,sup_app,k_apply]
  by_cases b : z ≤ x
  · have a := app_mono (le_refl (app s x)) b
    have w : comp (app (app s x) z) (app (app s x) x) = app (app s x) z :=
      le_antisymm (product_le d) ((meet (a.trans d) d).mpr ⟨le_rfl,a⟩)
    rw [annihilator_apply_of_le b,sup_eq_left.mpr (embed_bot_le _),
      sup_eq_left.mpr (embed_bot_le _),← comp_apply,w]
  rw [annihilator_apply_of_not_le b,sup_eq_right.mpr (le_embed_top _),
    sup_eq_right.mpr (le_embed_top _)]

theorem domain_certified (e s : Completion) : Certified (Domain e s) s := by
  apply certified_iff_join.mpr
  intro x y i j
  have d : row s x x = app box x := by
    apply ext_app
    intro f
    rw [row_at,i.diagonal,identity_apply,box_at]
  rw [d]
  exact sup_eq_right.mpr ((row_le_select j.1).trans_eq i.2)

/-- With exact enumeration, a certified set is recovered verbatim. -/
theorem domain_eq (h : Enumerates D e) (d : Certified D s) : Domain e s = D := by
  funext x
  apply propext
  constructor
  · intro i
    exact (Reflection.Finite.recognize h (certified_iff.mp d) x).mp i.2
  intro i
  refine ⟨?_,(certified_iff_select h).mp d _ i⟩
  rw [h.eq_boxes]
  exact le_iSup_of_le ⟨x,i⟩ le_rfl

theorem certified_iff_domain :
    Certified D s ↔ ∃ e, D = Domain e s := by
  refine ⟨fun h => ⟨boxes D,(domain_eq (boxes_enumerates D) h).symm⟩,?_⟩
  rintro ⟨e,rfl⟩
  exact domain_certified e s

end Hstar.Observation.Completion.Diagonal
