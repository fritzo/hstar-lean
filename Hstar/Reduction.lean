module

public import Hstar.Syntax
public import Mathlib.Logic.Relation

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

/-- Zero or more S/K computation steps: Mathlib's reflexive-transitive closure
of `Step`. Its general API (`single`, `head`, `trans`, induction principles)
comes from `Relation.ReflTransGen`. -/
abbrev Reduces : Term → Term → Prop := Relation.ReflTransGen Step

namespace Reduces

/-- Reduce in function position. -/
theorem app_left {f g : Term} (h : Reduces f g) (x : Term) :
    Reduces (.app f x) (.app g x) :=
  h.lift (fun f => Term.app f x) fun _ _ h => Step.app_left h x

/-- Reduce in argument position. -/
theorem app_right (f : Term) {x y : Term} (h : Reduces x y) :
    Reduces (.app f x) (.app f y) :=
  h.lift (Term.app f) fun _ _ h => Step.app_right f h

/-- Reduce both sides of an application. -/
theorem app {f g x y : Term} (hf : Reduces f g) (hx : Reduces x y) :
    Reduces (.app f x) (.app g y) :=
  (hf.app_left x).trans (hx.app_right g)

end Reduces

/-- The derived identity combinator computes to its argument in two steps. -/
theorem identity_apply (x : Term) : Reduces (.app .identity x) x :=
  .head (.s .k .k x) (.single (.k x (.app .k x)))

end Hstar
