module

public import Hstar.Syntax

/-!
# S/K reduction

These relations describe the S/K computational fragment under application.
They do not yet include join laws or characterize H* observational equality.
-/

@[expose] public section

namespace Hstar

/-- One S/K computation step, allowed in either side of an application. -/
inductive Step : Term → Term → Prop where
  | s (f g x : Term) :
      Step (.app (.app (.app .s f) g) x) (.app (.app f x) (.app g x))
  | k (x y : Term) : Step (.app (.app .k x) y) x
  | app_left {f g : Term} (h : Step f g) (x : Term) :
      Step (.app f x) (.app g x)
  | app_right (f : Term) {x y : Term} (h : Step x y) :
      Step (.app f x) (.app f y)

/-- Zero or more S/K computation steps. -/
inductive Reduces : Term → Term → Prop where
  | refl (x : Term) : Reduces x x
  | tail {x y z : Term} (h : Step x y) (hs : Reduces y z) : Reduces x z

namespace Reduces

/-- A single computation is also a reduction sequence. -/
theorem single {x y : Term} (h : Step x y) : Reduces x y :=
  .tail h (.refl y)

/-- Concatenate two reduction sequences. -/
theorem trans {x y z : Term} (hxy : Reduces x y) (hyz : Reduces y z) : Reduces x z := by
  induction hxy with
  | refl => exact hyz
  | tail h _ ih => exact .tail h (ih hyz)

/-- Reduce in function position. -/
theorem app_left {f g : Term} (h : Reduces f g) (x : Term) :
    Reduces (.app f x) (.app g x) := by
  induction h with
  | refl => exact .refl _
  | tail h _ ih => exact .tail (.app_left h x) ih

/-- Reduce in argument position. -/
theorem app_right (f : Term) {x y : Term} (h : Reduces x y) :
    Reduces (.app f x) (.app f y) := by
  induction h with
  | refl => exact .refl _
  | tail h _ ih => exact .tail (.app_right f h) ih

/-- Reduce both sides of an application. -/
theorem app {f g x y : Term} (hf : Reduces f g) (hx : Reduces x y) :
    Reduces (.app f x) (.app g y) :=
  (hf.app_left x).trans (hx.app_right g)

end Reduces

/-- The derived identity combinator computes to its argument in two steps. -/
theorem identity_apply (x : Term) : Reduces (.app .identity x) x :=
  .tail (.s .k .k x) (.tail (.k x (.app .k x)) (.refl x))

end Hstar
