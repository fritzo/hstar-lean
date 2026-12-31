module

public import Hstar.Oracle.ObserverUniverse
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverAlgebra

/-! # Characterizing partial substitution by a single composition inequality -/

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

/-- Postcomposition before substitution can only increase information. -/
def Lax (r : Completion) := (L ⋅ r ◆ B) ≤ (B ⋅ r ◆ B)

theorem lax_iff : Lax r ↔ ∀ g h, g ◆ (r ⋅ h) ≤ r ⋅ (g ◆ h) := by
  have l (g h : Completion) : (L ⋅ r ◆ B) ⋅ g ⋅ h = g ◆ (r ⋅ h) := by
    rw [comp_apply,tran_apply]
    exact comp_apply _ _ _
  have m (g h : Completion) : (B ⋅ r ◆ B) ⋅ g ⋅ h = r ⋅ (g ◆ h) := by
    rw [comp_apply]
    exact comp_apply _ _ _
  constructor
  · intro e g h
    rw [← l,← m]
    exact app_mono (app_mono e le_rfl) le_rfl
  intro e
  exact le_of_app_le fun g => le_of_app_le fun h => (l g h).le.trans ((e g h).trans_eq (m g h).symm)

theorem restrict_lax (i : D ◆ p = p) (c : Completion) : Lax (restrict c p) := by
  apply lax_iff.mpr
  intro g h
  apply le_of_app_le
  intro x
  rw [comp_apply,at_point,at_point,comp_apply]
  rcases dichotomy i x with e|e
  · rw [e,sup_eq_right.mpr (embed_bot_le _),sup_eq_right.mpr (embed_bot_le _)]
  exact (le_embed_top _).trans (e.ge.trans le_sup_left)

theorem Code.lax (a : Code r) : Lax r :=
  a.shape ▸ restrict_lax a.binary (r ⋅ I)

namespace Lax
variable (a : Lax r)
include a

theorem act (g h x : Completion) : g ⋅ (r ⋅ h ⋅ x) ≤ r ⋅ (g ◆ h) ⋅ x :=
  (comp_apply ..).ge.trans (app_mono (lax_iff.mp a _ _) le_rfl)

theorem binary : D ◆ (r ⋅ BOT) = r ⋅ BOT := by
  apply binary_of
  intro x
  by_cases i : r ⋅ BOT ⋅ x = BOT
  · exact .inl i
  have j : D ◆ BOT = BOT := by
    apply ext_app; intro y; rw [comp_apply,bot_apply,Reflection.Complement.div_zero]
  have e := a.act D BOT x
  rw [j,(Reflection.Complement.div_top _).mpr i] at e
  exact .inr (le_antisymm (le_embed_top _) e)

theorem constants (i : r ⋅ BOT ⋅ x = BOT) : C ⋅ r ⋅ x ◆ K ≤ I := by
  apply le_of_app_le
  intro y
  rw [comp_apply,tran_apply,identity_apply,← annihilator_apply_eq_bot]
  have j : annihilator y ◆ K ⋅ y = BOT := by
    apply ext_app
    intro z
    rw [comp_apply,k_apply,annihilator_apply_of_le le_rfl,bot_apply]
  exact le_antisymm ((a.act _ _ _).trans_eq (by rw [j,i])) (embed_bot_le _)

theorem argument (x : Completion) : extract ⋅ (C ⋅ r ⋅ x) ≤ r ⋅ I ⋅ x := by
  apply extract_le.mpr
  intro g h i
  rw [tran_apply]
  exact (a.act g h x).trans (app_mono (app_mono le_rfl i) le_rfl)

theorem shape : restrict (r ⋅ I) (r ⋅ BOT) = r := by
  apply ext_app; intro g; apply ext_app; intro x
  rw [at_point]
  apply le_antisymm
  · have j : g ◆ I = g := by apply ext_app; intro z; rw [comp_apply,identity_apply]
    exact sup_le (app_mono (app_mono le_rfl (embed_bot_le _)) le_rfl)
      ((a.act _ _ _).trans_eq (by rw [j]))
  rcases dichotomy a.binary x with i|i
  · have k := app_mono (evaluation.mpr ⟨a.constants i,a.argument x⟩) (le_refl g)
    rw [tran_apply,evaluate_at] at k
    exact k.trans le_sup_right
  exact (le_embed_top _).trans (i.ge.trans le_sup_left)

end Lax

theorem nature : U ⋅ r = r ↔ V ⋅ r = r ∧ Lax r := by
  rw [member_U]
  exact ⟨fun a => ⟨a.closed,a.lax⟩,fun a => ⟨a.1,a.2.binary,a.2.shape⟩⟩

theorem lax_upper (f g : Completion) : B ⋅ g ◆ (U ⋅ f) ≤ U ⋅ f ◆ (B ⋅ g) :=
  le_of_app_le fun h => (comp_apply ..).le.trans
    ((lax_iff.mp (classify_code f).lax g h).trans_eq (comp_apply ..).symm)

end Domain
end Dependent
end Hstar.Observation.Completion
