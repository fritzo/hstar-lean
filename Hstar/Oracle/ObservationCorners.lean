module

public import Hstar.Oracle.ObservationCover
import Hstar.Oracle.ChoicesCorners
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Two distinguishable alternatives cannot share an observation region -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

namespace Cover
variable {X : Set Completion} {p : ℕ → Completion} {i : ℕ} {x y : Completion}

/-- A binary choice is live on every input. At x it can use only the left
branch, and at y only the right branch. -/
def Splits (X : Set Completion) (x y : Completion) : Prop :=
  ∃ f, (∀ z ∈ X, f •ₐ z •ₐ TOP •ₐ TOP = TOP) ∧
    f •ₐ x •ₐ BOT •ₐ TOP = BOT ∧ f •ₐ y •ₐ TOP •ₐ BOT = BOT

def switch (f u v : Completion) := C •ₐ (C •ₐ f •ₐ u) •ₐ v

theorem switch_at (f u v z : Completion) :
    switch f u v •ₐ z = f •ₐ z •ₐ u •ₐ v := by rw [switch,tran_apply,tran_apply]

theorem flat (k : Tests X p) (j : x ∈ region X (p i)) (l : y ∈ region X (p i)) :
    ¬ Splits X x y := by
  rintro ⟨f,t,a,b⟩
  let g := B •ₐ p i ○ (C ○ (C •ₐ f))
  have e (u v : Completion) : g •ₐ u •ₐ v = p i •ₐ switch f u v := by
    unfold g
    rw [comp_apply,comp_apply,TraceTest.blue]
    rfl
  apply k.2 (switch f TOP TOP) (by intro z h; rw [switch_at,t _ h]) i
  rw [← e]
  apply Choices.corner
  · rw [e]
    refine le_antisymm ((app_mono le_rfl (le_annihilator_iff.mpr ?_)).trans_eq l.2)
      (embed_bot_le _)
    rw [switch_at,b]
  rw [e]
  refine le_antisymm ((app_mono le_rfl (le_annihilator_iff.mpr ?_)).trans_eq j.2)
    (embed_bot_le _)
  rw [switch_at,a]

end Cover

end Hstar.Observation.Completion.Relabel
