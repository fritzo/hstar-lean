module

public import Hstar.KernelQuote.Frame
public import Hstar.KernelQuote.Profiles
public import Hstar.KernelQuote.Residual
import Hstar.KernelQuote.Language

/-! # The coarsest compatible order preserving positive kernel answers -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Completion)

abbrev Judgement := Lean.Expr → Lean.ConstantVal → Prop

variable (R : Judgement)

/-- Frames are applied from the inside out. Only a final goal can give a positive answer. -/
def ask (x : Lean.Expr) : List Letter → Prop
  | [] => False
  | .inl f :: w => ask (f.fill x) w
  | .inr g :: w => w = [] ∧ R x g

def view (x : Lean.Expr) := profile letter.list (ask R) x

theorem view_le (x y : Lean.Expr) :
    view R x ≤ view R y ↔ ∀ w, ask R x w → ask R y w :=
  profile_le _ _ x y

theorem view_eq (x y : Lean.Expr) :
    view R x = view R y ↔ ∀ w, ask R x w ↔ ask R y w :=
  profile_eq _ _ x y

theorem view_frame (f : Frame) (x : Lean.Expr) :
    after (letter.put (.inl f)) (view R x) = view R (f.fill x) :=
  derivative letter (ask R) (a := .inl f) (x := x) (y := f.fill x)
    (fun w => by rw [ask])

theorem compatible (f : Frame) {x y : Lean.Expr} (h : view R x ≤ view R y) :
    view R (f.fill x) ≤ view R (f.fill y) := by
  rw [← view_frame, ← view_frame]
  exact derivative_mono _ h

theorem adequate {x y : Lean.Expr} (h : view R x ≤ view R y) (g : Lean.ConstantVal) :
    R x g → R y g := by
  simpa only [ask,true_and] using (view_le R x y).mp h [.inr g]

/-- Even compatibility with the primitive frames already forces contextual inclusion. -/
theorem greatest {S : Lean.Expr → Lean.Expr → Prop}
    (mon : ∀ f : Frame, ∀ x y, S x y → S (f.fill x) (f.fill y))
    (obs : ∀ x y, S x y → ∀ g, R x g → R y g)
    {x y : Lean.Expr} (h : S x y) : view R x ≤ view R y := by
  rw [view_le]
  intro w
  induction w generalizing x y with
  | nil => simp [ask]
  | cons a w ih =>
    cases a with
    | inl f =>
      rw [ask,ask]
      exact ih (mon f x y h)
    | inr g =>
      rw [ask,ask]
      exact fun a => ⟨a.1,obs x y h g a.2⟩

/-- The fields can be changed separately, even when the input occurs twice. -/
theorem view_application {x y u v : Lean.Expr}
    (e : view R x = view R y) (d : view R u = view R v) :
    view R (.app x u) = view R (.app y v) := by
  calc
    _ = view R (.app y u) := by
      simpa only [view_frame,Frame.fill] using
        congrArg (after (letter.put (.inl (.appFn u)))) e
    _ = _ := by
      simpa only [view_frame,Frame.fill] using
        congrArg (after (letter.put (.inl (.appArg y)))) d

end Hstar.KernelQuote
