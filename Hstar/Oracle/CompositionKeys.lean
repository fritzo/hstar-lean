module

public import Hstar.Oracle.CompositionAdjoint
public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.TestBand
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompositionTest
import Hstar.Oracle.LaxTest

/-! # Short spellings and local consequences of the composition adjunction -/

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
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Z" => embed (Algebra.denote boundPairs)
namespace Choice
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
open DataTerms (value value_comp value_app)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp

/-- L q y = Z (q composed with J (K y)). -/
theorem compact_at (q y : Completion) : L ⋅ q ⋅ y = Z ⋅ (q ◆ (J ⋅ (K ⋅ y))) := by
  rw [at_arg]
  congr 1
  apply ext_app
  intro a
  apply ext_app
  intro x
  rw [body_at,comp_apply,j_apply,sup_comm]

def key := (.app .b boundPairs) ∙ (Term.c ▹ .b ▹ (Term.j ∙ Term.k)) ∙ Term.b

theorem short : value key = L := by
  unfold key
  simp only [value_comp,value_app]
  apply ext_app
  intro q
  apply ext_app
  intro y
  change ((B ⋅ Z) ◆ (C ⋅ B ⋅ (J ◆ K)) ◆ B) ⋅ q ⋅ y = _
  rw [comp_apply,comp_apply,tran_apply,compact_at]
  change (Z ◆ ((B ⋅ q) ◆ (J ◆ K))) ⋅ y = _
  rw [comp_apply,comp_apply,comp_apply]
  rfl

theorem short_semi : value (.app .closure key) = SEMI := by
  rw [value_app,short]
  exact collapse

theorem one_sided {p : Completion} (k : p ≤ B ⋅ p) : B ⋅ p ≤ p := ((lax p).mp k).le

theorem pointwise {p : Completion} (k : p ≤ B ◆ p) : B ◆ p ≤ p :=
  (composition_test.mpr ((rows p).mp k)).le

theorem adjoint_comp (p q : Completion) : L ◆ p ≤ q ↔ p ≤ B ◆ q := by
  constructor <;> intro h <;> apply le_of_app_le <;> intro x
  · rw [comp_apply,← adjoint,← comp_apply]
    exact app_mono h le_rfl
  rw [comp_apply,adjoint,← comp_apply]
  exact app_mono h le_rfl

theorem adjoint_eq : L ◆ B = I := ext_app fun p => by rw [comp_apply,retract,identity_apply]

theorem adjoint_le : I ≤ B ◆ L := le_of_app_le fun p => by
  rw [comp_apply,identity_apply]
  exact expand p

theorem lax_action {p : Completion} (k : p ≤ B ◆ p) (f : Completion) :
    B ◆ keep p f = keep p (B ◆ f) := by
  apply ext_app
  intro x
  rw [comp_apply,keep_apply,keep_apply,comp_apply]
  rcases test_iff.mp ((rows p).mp k) x with e|e|e
  · rw [e,bot_apply,bot_apply,composition_iff.mpr (.inl rfl)]
  · rw [e,identity_apply,identity_apply]
  rw [e,top_apply,top_apply,composition_iff.mpr (.inr (.inr rfl))]

end Choice
end Dependent
end Hstar.Observation.Completion
