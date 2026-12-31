module

public import Hstar.Oracle.TestLimit
public import Hstar.Oracle.TypeBound
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueRows

/-! # Boundaries between test, image and order presentations

Uniform proof families reveal obstructions already at propositional types.
An equality may need a bound instead of an image. Negating it may in turn
require leaving the fragment described by a bound in the parameter.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "C" => embed (Algebra.denote Term.c)

theorem Test.of_top {p : Completion} (a : Test p) (i : Pass p TOP) : p = K ⋅ I := by
  have h : Pass p BOT := by
    rcases test_iff.mp a BOT with k|k|k
    · have n : p ≠ BOT := by
        intro h
        rw [Pass,h,bot_apply] at i
        exact bot_ne_id i
      exact (top_ne_id ((DataPrograms.open_gate k n).symm.trans i)).elim
    · exact k
    exact (top_ne_id (le_antisymm ((k.ge.trans (app_mono le_rfl (embed_bot_le TOP))).trans_eq i)
      (le_embed_top _))).elim
  apply ext_app
  intro x
  rw [k_apply]
  exact convex p (embed_bot_le x) (le_embed_top x) h i

/-- The partial image of any program is inhabited precisely when its gate
admits some parameter. If a uniformly presented family has an inhabitant
at the greatest index, the same parameter works at every index. -/
theorem common_parameter {p : Completion} (a : ∀ x, Test (p ⋅ x)) {i : Completion}
    (h : Pass (p ⋅ TOP) i) (x : Completion) : Pass (p ⋅ x) i := by
  have t : Test (C ⋅ p ⋅ i) := by
    apply test_iff.mpr
    intro y
    rw [tran_apply]
    exact test_iff.mp (a y) _
  have k : Pass (C ⋅ p ⋅ i) TOP := by rw [Pass,tran_apply]; exact h
  rw [Pass,← tran_apply p i x,t.of_top k,k_apply]

theorem no_top_family (p : Completion) (a : ∀ x, Test (p ⋅ x)) :
    ¬∀ x, (∃ i, Pass (p ⋅ x) i) ↔ x = TOP := by
  intro n
  obtain ⟨i,h⟩ := (n TOP).mpr rfl
  exact bot_ne_top ((n BOT).mp ⟨i,common_parameter a h _⟩)

/-- A constant family with no members. -/
def emptyFamily : Bound := ⟨TOP,BOT⟩

theorem impossible (x y : Completion) : ¬ (emptyFamily.atIndex x).Has y := by
  simp only [Bound.Has,Bound.atIndex,emptyFamily,top_apply,bot_apply]
  exact fun h => bot_ne_top (le_antisymm (embed_bot_le _) h)

/-- As a family in the index, negation of equality to a single program
need not be given by any pair of completed lower and upper programs. -/
theorem Infinite.negation (A : DataPrograms ℕ) (D : Bound) :
    ¬∀ f, D.Has f ↔ f ≠ domain A := by
  intro n
  have k (i : ℕ) : D.Has (initial A i) := by
    apply (n _).mpr
    intro h
    have e := misses A i
    rw [h] at e
    exact bot_ne_id (e.symm.trans (accepts A i))
  have h := D.directed (increasing A).directed_le k
  rw [limit,n] at h
  exact h rfl

/-- No general conversion from the absence-of-roots case to an order
comparison in the varying *domain* of a dependent product. The output
family and the proposed function can even be constant. -/
theorem no_product_bound (A : DataPrograms ℕ) (D : Bound) :
    ¬∀ f, D.Has f ↔ Reflection.NoRoot
      (emptyFamily.challenge (Bound.equate (K ⋅ f) (K ⋅ Infinite.domain A)) I) := by
  intro n
  apply Infinite.negation A D
  intro f
  rw [n,Bound.challenge_iff]
  simp only [Bound.equate_iff,k_apply,impossible,imp_false]
  exact ⟨fun h => h BOT,fun h _ => h⟩

end Dependent
end Hstar.Observation.Completion
