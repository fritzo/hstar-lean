module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
public import Hstar.Oracle.GuardedGeneration

/-! # Enumerating freely branching data with independent child choices

A single fixed point closes an enumeration under an arbitrary binary program.
The two recursive calls bind separate children. Neither the program nor its
callback needs to preserve joins in argument position.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation

open ClosedLambda
local notation "B" => embed (Algebra.denote Term.b)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

/-- The least subset containing the seeds and closed under a binary program. -/
inductive Generated (D : Completion → Prop) (b : Completion) : Completion → Prop where
  | seed {x : Completion} : D x → Generated D b x
  | fork {x y : Completion} : Generated D b x → Generated D b y → Generated D b (app (app b x) y)

/-- Join of boxes, used as the specification of an enumeration. -/
def boxes (D : Completion → Prop) := ⨆ x : {x // D x}, app box x.val

theorem boxes_enumerates (D : Completion → Prop) : Enumerates D (boxes D) := by
  intro f
  simp only [boxes, iSup_app_left, box_at]

theorem Enumerates.eq_boxes {D : Completion → Prop} {e : Completion} (he : Enumerates D e) :
    e = boxes D := ext_app fun f => (he f).trans (boxes_enumerates D f).symm

/-- Run a callback f on all seeds and on b x y for independently bound x,y. -/
def binaryBody : Expr (Fin 4) :=
  .const .j ⋆ (v3 ⋆ v0) ⋆ (v1 ⋆ (.const .b ⋆ v1 ⋆ (.const .b ⋆ (.const .b ⋆ v0) ⋆ v2)))

def binaryTerm : Term := Expr.closeFin binaryBody.bindFin.bindFin.bindFin.bindFin

def step (e b : Completion) := app (app (embed (Algebra.denote binaryTerm)) e) b

def closeBinary (e b : Completion) := app Y (step e b)

private theorem step_at (e b a f : Completion) :
    app (app (step e b) a) f = app e f ⊔ app a (comp a (comp (app B f) b)) := by
  unfold step
  approximate_completion
  change Behavior.app (Behavior.app (Behavior.app (Behavior.app (lam4 binaryBody) _) _) _) _ = _
  unfold binaryBody
  simp only [lam4_apply, Algebra.eval]
  exact Behavior.j_apply _ _

private theorem unfold_binary (e b : Completion) :
    closeBinary e b = app (step e b) (closeBinary e b) := by
  unfold closeBinary
  approximate_completion
  rw [Behavior.leastFixedPoint_apply, ← Behavior.fixed_unfold]

private theorem both_at (a f b x y : Completion)
    (hx : app box x ≤ a) (hy : app box y ≤ a) :
    app f (app (app b x) y) ≤ app a (comp a (comp (app B f) b)) := by
  have h := app_mono hx (le_refl (comp a (comp (app B f) b)))
  rw [box_at, comp_apply, comp_apply] at h
  have k := app_mono hy (le_refl (comp f (app b x)))
  rw [box_at, comp_apply] at k
  exact k.trans h

variable {D : Completion → Prop} {e : Completion} (b : Completion)

theorem generated_box_le (he : Enumerates D e) {x : Completion} (hx : Generated D b x) :
    app box x ≤ closeBinary e b := by
  induction hx with
  | @seed x hx =>
    apply le_of_app_le
    intro f
    rw [unfold_binary, step_at, he]
    rw [box_at]
    exact (le_iSup (fun i : {i // D i} => app f i.val) ⟨x, hx⟩).trans le_sup_left
  | fork _ _ hl hr =>
    apply le_of_app_le
    intro f
    rw [unfold_binary, step_at, box_at]
    exact (both_at _ _ _ _ _ hl hr).trans le_sup_right

/-- Exact equality with the specified supremum on all completed callbacks. -/
theorem closeBinary_eq (he : Enumerates D e) : closeBinary e b = boxes (Generated D b) := by
  refine le_antisymm (Y_le ?_) (iSup_le fun i => generated_box_le b he i.property)
  apply le_of_app_le
  intro f
  rw [step_at, he, boxes_enumerates, boxes_enumerates]
  refine sup_le (iSup_le fun i => le_iSup_of_le ⟨_, .seed i.property⟩ le_rfl) ?_
  refine iSup_le fun i => ?_
  rw [comp_apply, comp_apply, boxes_enumerates]
  refine iSup_le fun j => le_iSup_of_le ⟨_, .fork i.property j.property⟩ ?_
  exact (comp_apply f (app b i.val) j.val).le

theorem closeBinary_enumerates (he : Enumerates D e) :
    Enumerates (Generated D b) (closeBinary e b) := by
  rw [closeBinary_eq b he]
  exact boxes_enumerates _

/-- One comparison certifies structural induction for the entire binary algebra. -/
theorem binary_induction {A : Completion → Prop} {g : Completion} (he : Enumerates D e)
    (hg : Guards A g) (hi : Isolated A) (hz : ∀ x, D x → A x)
    (hs : ∀ x y, A x → A y → A (app (app b x) y)) :
    Covers g (closeBinary e b) ↔ ∀ P : Completion → Prop, (∀ x, D x → P x) →
      (∀ x y, A x → A y → P x → P y → P (app (app b x) y)) → ∀ x, A x → P x := by
  have sub (x) (hx : Generated D b x) : A x := by
    induction hx with
    | seed h => exact hz _ h
    | fork _ _ l r => exact hs _ _ l r
  rw [covers_iff_subset hg hi (closeBinary_enumerates b he) sub]
  constructor
  · intro h P leaf node x hx
    have mem := h x hx
    clear hx
    induction mem with
    | seed a => exact leaf _ a
    | fork l r hl hr => exact node _ _ (sub _ l) (sub _ r) hl hr
  intro h
  exact h _ (fun _ hx => .seed hx) (fun _ _ _ _ l r => .fork l r)

end Hstar.Observation.Completion.Generation
