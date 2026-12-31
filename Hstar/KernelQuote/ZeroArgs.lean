module

public import Hstar.KernelQuote.Extension
public import Hstar.KernelQuote.Literal
public import Hstar.KernelQuote.JoinBasis
import Hstar.KernelQuote.ProjectionReduction
import Hstar.KernelQuote.Separation

/-! # Finite derivations of missing answers -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open Development
local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom

namespace Table

variable {n : Nat} {s : Bundle} (i : basis ⊆ s)
include i

theorem dispatch_zero (p : Bits n) (xs : Fin n → Term) (tail : List Term)
    (h : ∀ k, p k = true → Proves s (.eq (spine (xs k) tail) BOT)) :
    Proves s (.eq (spine (dispatch (code p) xs) tail) BOT) := by
  suffices e : ∀ is : List (Fin n),
      Proves s (.eq (spine (choices p projection is) (List.ofFn xs ++ tail)) BOT) by
    simpa only [dispatch,code,spine,List.foldl_append] using e (List.finRange n)
  intro is
  induction is with
  | nil => exact zero_args i _
  | cons k is ih =>
    rw [choices]
    split
    · rename_i a
      refine merge_zero i ?_ ih
      have d := Spine.reduce (Head.basic (head i)) (projection_reduce k xs)
      simpa only [spine,List.foldl_append] using
        Proves.trans (congruent d tail) (h k a)
    exact ih

theorem read_zero (p : Bits n) (k : Fin n) (h : p k ≠ true) :
    Proves s (.eq (read (code p) k) BOT) := by
  unfold read
  apply dispatch_zero i p _ []
  intro l e
  rw [ite_eq_right (show l ≠ k from fun a => h (a ▸ e))]
  exact .refl _

omit i in
theorem feed_reduce (xs : List Term) (p : Term) :
    Reduces (feed xs ▹ p) (spine p xs) := by
  induction xs generalizing p with
  | nil => exact identity_apply _
  | cons x xs ih =>
    refine (Hstar.comp_apply _ _ _).trans ?_
    have r : Reduces (.s ▹ .identity ▹ (.k ▹ x) ▹ p) (p ▹ x) :=
      .head (.s _ _ _) ((identity_apply _).app (.single (.k _ _)))
    exact (r.app_right _).trans (ih _)

end Table

end Hstar.KernelQuote
