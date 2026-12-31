module

public import Hstar.Oracle.CompositionAdjoint
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A sparse binary relation for moving factors across comparisons -/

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
namespace Sparse
variable {f g h k x y p q : Completion}

def Adj (f g : Completion) := ∀ x y, f ⋅ x ≤ y ↔ x ≤ g ⋅ y

theorem adj_iff : Adj f g ↔ I ≤ g ◆ f ∧ f ◆ g ≤ I := by
  constructor
  · intro h
    constructor <;> apply le_of_app_le <;> intro x <;> rw [identity_apply,comp_apply]
    · exact (h ..).mp le_rfl
    exact (h ..).mpr le_rfl
  rintro ⟨l,r⟩ x y
  have a := app_mono l (le_refl x)
  have b := app_mono r (le_refl y)
  rw [identity_apply,comp_apply] at a b
  exact ⟨fun t => a.trans (app_mono le_rfl t),fun t => (app_mono le_rfl t).trans b⟩

theorem Adj.transpose (a : Adj f g) (x y : Completion) :
    f ◆ x ≤ y ↔ x ≤ g ◆ y := by
  constructor <;> intro h <;> apply le_of_app_le <;> intro z
  · rw [comp_apply,← a,← comp_apply]
    exact app_mono h le_rfl
  rw [comp_apply,a,← comp_apply]
  exact app_mono h le_rfl

theorem Adj.other (a : Adj f g) (x y : Completion) :
    x ◆ g ≤ y ↔ x ≤ y ◆ f := by
  obtain ⟨l,r⟩ := adj_iff.mp a
  constructor
  · intro h
    apply le_of_app_le
    intro z
    have e := app_mono l (le_refl z)
    rw [identity_apply,comp_apply] at e
    rw [comp_apply]
    exact (app_mono le_rfl e).trans ((comp_apply ..).ge.trans (app_mono h le_rfl))
  intro h
  apply le_of_app_le
  intro z
  have e := app_mono r (le_refl z)
  rw [identity_apply,comp_apply] at e
  rw [comp_apply]
  exact (app_mono h le_rfl).trans ((comp_apply ..).le.trans (app_mono le_rfl e))

theorem Adj.dual (a : Adj f g) (b : Adj h k) : f ≤ h ↔ k ≤ g := by
  rw [← show I ≤ g ◆ h ↔ f ≤ h from by
    rw [← a.transpose,show f ◆ I = f by
      apply ext_app; intro x; rw [comp_apply,identity_apply]]]
  rw [← b.other,show I ◆ k = k by
    apply ext_app; intro x; rw [comp_apply,identity_apply]]

theorem Adj.right (a : Adj f g) (b : Adj f k) : g = k :=
  le_antisymm ((b.dual a).mp le_rfl) ((a.dual b).mp le_rfl)

theorem Adj.left (a : Adj f g) (b : Adj h g) : f = h :=
  le_antisymm ((a.dual b).mpr le_rfl) ((b.dual a).mpr le_rfl)

theorem Adj.comp (a : Adj f g) (b : Adj h k) : Adj (f ◆ h) (k ◆ g) := by
  intro x y
  rw [comp_apply,comp_apply,a,b]

theorem Adj.post (a : Adj f g) : Adj (B ⋅ f) (B ⋅ g) := a.transpose

theorem Adj.pre (a : Adj f g) : Adj (C ⋅ B ⋅ g) (C ⋅ B ⋅ f) := by
  intro x y
  rw [tran_apply,tran_apply]
  exact a.other x y

theorem Adj.closure (a : Adj f g) : V ⋅ (g ◆ f) = g ◆ f := by
  obtain ⟨l,r⟩ := adj_iff.mp a
  apply closure_of_extensive
  · intro x
    exact (identity_apply _).ge.trans (app_mono l le_rfl)
  intro x
  have e := app_mono r (le_refl (f ⋅ x))
  rw [comp_apply,identity_apply] at e
  rw [comp_apply,comp_apply]
  exact app_mono le_rfl e

theorem bottom : Adj BOT TOP := by
  intro x y
  rw [bot_apply,top_apply]
  exact iff_of_true (embed_bot_le _) (le_embed_top _)

theorem composition : Adj Choice.L B := Choice.adjoint

end Sparse
end Dependent
end Hstar.Observation.Completion
