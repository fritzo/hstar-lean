module

public import Hstar.Oracle.ObserverCollection
import Hstar.Oracle.ObserverMembership
import Hstar.Oracle.DiagonalBoundary
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.TestBand

/-! # A comparison lost on generating an observer type -/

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
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I

theorem Code.cross (a : Code r) (l : Has r K) (m : Has r (K ⋅ I)) : Has r BOT := by
  have least := a.least (mt a.empty_iff.mp (fun n => n ⟨_,l⟩))
  have z : r ⋅ I ⋅ BOT = BOT := by
    apply Diagonal.crossed
    · apply le_antisymm _ (embed_bot_le _)
      exact (app_mono (app_mono (least.2 l) le_rfl) le_rfl).trans_eq (k_apply ..)
    apply le_antisymm _ (embed_bot_le _)
    exact (app_mono (app_mono (least.2 m) le_rfl) le_rfl).trans_eq
      ((congrArg (fun f => f ⋅ BOT) (k_apply I TOP)).trans (identity_apply _))
  exact z ▸ (show Has r (r ⋅ I ⋅ BOT) from least.1)

def booleans (x : Completion) := x = K ∨ x = K ⋅ I

theorem lost : (∀ x, booleans x → K ⋅ I ⋅ x ≤ C ⋅ (E ⋅ I) ⋅ I ⋅ x) ∧
    ¬ K ⋅ I ≤ generated booleans ⋅ (C ⋅ (E ⋅ I) ⋅ I) := by
  constructor
  · rintro _ (rfl|rfl) <;> simp only [k_apply,tran_apply,identity_apply,le_refl]
  intro h
  have i := (generated_code booleans).cross (include_member (.inl rfl))
    (include_member (.inr rfl))
  have j := ((generated_code booleans).upper _ _).mp h _ i
  rw [k_apply,tran_apply,tran_apply,identity_apply,bot_apply,bot_apply] at j
  exact bot_ne_id (le_antisymm (embed_bot_le _) j)

end Domain
end Dependent
end Hstar.Observation.Completion
