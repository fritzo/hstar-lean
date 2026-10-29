import Hstar.Syntax

/-!
# S/K reduction

These relations describe the S/K computational fragment under application.
They do not yet include join laws or characterize H* observational equality.
-/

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

/-- The derived identity combinator computes to its argument in two steps. -/
theorem identity_apply (x : Term) : Reduces (.app .identity x) x :=
  .tail (.s .k .k x) (.tail (.k x (.app .k x)) (.refl x))

end Hstar
