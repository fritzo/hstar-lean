module

public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.DiagonalTest
import Hstar.Oracle.DiagonalSelectors

/-! # Finite equality on the image of an injection

Suppose the source has both a finite enumerator and a finite certificate.
An injective finite program preserves finite certifiability exactly when
its inverse on the image has a finite program.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)
local notation "C" => embed (Algebra.denote Term.c)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

/-- Compare two inputs after sending them through the same program. -/
def pull (f t : Term) := shift f ◆ (shift f ▹ t)

private theorem shift_eq (f : Term) : value (shift f) = Orbit.shift (value f) := by
  rw [shift,value_app,value_app]
  rfl

theorem pull_at (f t : Term) (x y : Completion) :
    app (app (value (pull f t)) x) y =
      app (app (value t) (app (value f) x)) (app (value f) y) := by
  rw [pull,value_comp,value_app,shift_eq,comp_apply,Orbit.shift_at,Orbit.shift_at]

variable {D E : Set Completion} {f t e u : Term}

theorem Certified.pullback (h : Certified E (value t))
    (m : Set.MapsTo (app (value f)) D E) (i : Set.InjOn (app (value f)) D) :
    Certified D (value (pull f t)) := by
  refine certified_iff.mpr fun x hx => ⟨?_,fun y hy n => ?_⟩
  · rw [pull_at,h.1 _ (m hx)]
  rw [pull_at,h.off (m hx) (m hy) (fun d => n (i hy hx d.symm))]

/-- Enumerate x in the source, returning x when f x matches the input. -/
def inverse (e f t : Term) := e ◆ (Term.c ▹ Term.s ▹ Term.identity) ◆ shift f ◆ t

theorem invert (h : Enumerates D (value e)) (i : Set.InjOn (app (value f)) D)
    (d : Certified (app (value f) '' D) (value t)) :
    Set.LeftInvOn (app (value (inverse e f t))) (app (value f)) D := by
  intro x hx
  simp only [inverse,value_comp,value_app,shift_eq,comp_apply,
    show value .c = C from rfl,show value .s = S from rfl,show value .identity = I from rfl,
    tran_apply]
  rw [h]
  simp only [subs_apply,identity_apply,Orbit.shift_at]
  refine le_antisymm (iSup_le fun y => ?_) (le_iSup_of_le ⟨x,hx⟩ ?_)
  · by_cases a : y.val = x
    · rw [a,d.1 _ (Set.mem_image_of_mem _ hx),identity_apply]
    rw [d.off (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ y.property)
      (fun eq => a (i y.property hx eq.symm)),bot_apply]
    exact embed_bot_le _
  rw [d.1 _ (Set.mem_image_of_mem _ hx),identity_apply]

theorem finite_image (h : Enumerates D (value e)) (c : Certified D (value u))
    (i : Set.InjOn (app (value f)) D) :
    (∃ t, Certified (app (value f) '' D) (value t)) ↔
      ∃ p, Set.LeftInvOn (app (value p)) (app (value f)) D := by
  constructor
  · rintro ⟨t,d⟩
    exact ⟨_,invert h i d⟩
  rintro ⟨p,d⟩
  refine ⟨_,c.pullback (f := p) ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rwa [d hx]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
  rw [d hx,d hy] at eq
  rw [eq]

end Hstar.Observation.Completion.Diagonal
