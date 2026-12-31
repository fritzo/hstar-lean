module

public import Hstar.KernelQuote.Selectors
public import Hstar.KernelQuote.HeadRules
import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.CompletedOrder
import Hstar.KernelQuote.Separation

/-! # Two ordinary join equations for negative evidence -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open Development
local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom

namespace Table

def distribute : Family := fun x =>
  ⟨[],.eq ((x 0).join (x 1) ▹ x 2) ((x 0 ▹ x 2).join (x 1 ▹ x 2))⟩

def emptyJoin := ground ⟨[],.eq (Term.bottom.join BOT) BOT⟩

def basis := Head.rules ++ [distribute,emptyJoin]

theorem basis_sound : Certified basis := by
  apply Head.certified.append
  refine certified_cons ?_ (certified_cons ?_ Reflection.Work.nil)
  · intro σ _
    simp only [distribute,Claim.True,DataTerms.value_app,join_value,sup_app]
  intro σ _
  simp only [emptyJoin,ground,Claim.True,join_value,sup_idem]

variable {s : Bundle} (i : basis ⊆ s)
include i

theorem head : Head.rules ⊆ s := fun _ h => i (List.mem_append_left _ h)

theorem join_step (x y z : Term) :
    Proves s (.eq (x.join y ▹ z) ((x ▹ z).join (y ▹ z))) :=
  .fire (i (List.mem_append_right _ (.head _))) (Spine.args x y z) (fun _ h => nomatch h)

theorem zero : Proves s (.eq (Term.bottom.join BOT) BOT) :=
  .fire (i (List.mem_append_right _ (.tail _ (.head _)))) (fun _ => BOT) (fun _ h => nomatch h)

theorem zero_args (xs : List Term) : Proves s (.eq (spine BOT xs) BOT) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact .trans (congruent (Head.bot (head i) x) xs) ih

theorem distribute_args (x y : Term) (xs : List Term) :
    Proves s (.eq (spine (x.join y) xs) ((spine x xs).join (spine y xs))) := by
  induction xs generalizing x y with
  | nil => exact .refl _
  | cons z xs ih => exact .trans (congruent (join_step i x y z) xs) (ih _ _)

theorem merge_zero {x y : Term} {xs : List Term}
    (a : Proves s (.eq (spine x xs) BOT)) (b : Proves s (.eq (spine y xs) BOT)) :
    Proves s (.eq (spine (merge x y) xs) BOT) := by
  unfold merge
  split
  · exact b
  split
  · exact a
  exact .trans (distribute_args i x y xs)
    (.trans (.ap (.ap (.refl Term.j) a) b) (zero i))

end Table

end Hstar.KernelQuote
