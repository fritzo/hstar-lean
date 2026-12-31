module

public import Hstar.Oracle.ConditionalMaximum
import Hstar.Oracle.ChoicesCorners
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.TraceTest
public import Hstar.A.CompletedPairs

/-! # Every zero test distributes over the join of two maximal conditional failures -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

namespace Cover
variable {X : Set Completion} {x y : Completion}
local notation "J" => embed (Algebra.denote Term.j)

def merge (p d e : Completion) :=
  B •ₐ p ○ (C •ₐ B •ₐ e) ○ (J ○ d)

theorem merge_at (p d e u v : Completion) :
    merge p d e •ₐ u •ₐ v = p •ₐ (d •ₐ u ⊔ e •ₐ v) := by
  rw [merge,comp_apply,comp_apply,comp_apply,TraceTest.blue,tran_apply,TraceTest.blue,j_apply]

theorem both (j : x ∈ X) (l : y ∈ X) (p : Completion)
    (a : p •ₐ exceptionAt X x = BOT) (b : p •ₐ exceptionAt X y = BOT) :
    p •ₐ (exceptionAt X x ⊔ exceptionAt X y) = BOT := by
  unfold exceptionAt
  rw [← merge_at]
  apply Choices.corner
  · rw [merge_at,← exceptionAt,sup_eq_left.mpr (common j)]
    exact a
  rw [merge_at,← exceptionAt,sup_eq_right.mpr (common l)]
  exact b

theorem full_at {z : Completion} (k : DistinctAt X x z ∨ DistinctAt X y z) :
    (exceptionAt X x ⊔ exceptionAt X y) •ₐ z = TOP := by
  rw [sup_app]
  rcases k with a|b
  · rw [sees a,sup_eq_left.mpr (le_embed_top _)]
  rw [sees b,sup_eq_right.mpr (le_embed_top _)]

end Cover

end Hstar.Observation.Completion.Relabel
