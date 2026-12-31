module

public import Hstar.Oracle.DoubleJoin
public import Hstar.Oracle.ObserverQuantifier
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverBound
import Hstar.Oracle.ObserverGuard
import Hstar.Oracle.SparseSeeds
import Hstar.Oracle.TestBand

/-! # A nonempty observer domain without a greatest point -/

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
open Sparse

def branch := restrict I (D ◆ challenge)

theorem branch_code : Code branch := by
  apply restrict_code whole.closed
  · apply binary_of
    intro x
    rw [comp_apply]
    exact dichotomy (names_iff.mp name_bot).2.2 _
  apply le_of_app_le
  intro x
  rw [comp_apply,identity_apply]

theorem branch_iff : Has branch x ↔ challenge ⋅ x = BOT := by
  rw [branch,has_restrict,identity_apply,and_iff_left rfl,comp_apply,name_bot.zero]
  exact ⟨fun h => le_antisymm h (embed_bot_le _),fun h => h.le⟩

theorem selectors : Has branch K ∧ Has branch (K ⋅ I) :=
  ⟨branch_iff.mpr (by rw [challenge_at,k_apply,k_apply]),
   branch_iff.mpr (by rw [challenge_at,k_apply,identity_apply])⟩

theorem no_maximum : ¬ ∃ z, IsGreatest {x | Has branch x} z := by
  rintro ⟨z,k⟩
  have l := sup_le (k.2 selectors.1) (k.2 selectors.2)
  have m := (app_mono (le_refl challenge) l).trans_eq (branch_iff.mp k.1)
  rw [challenge_at] at m
  simp only [sup_app,k_apply,identity_apply,sup_eq_right.mpr (embed_bot_le _)] at m
  exact bot_ne_id (le_antisymm (embed_bot_le _) (le_sup_left.trans m))

theorem strict_extension : (¬ ∃ u, Names u (branch ⋅ BOT)) ∧
    ∃ q, Names (branch ⋅ BOT) q ∧ ∀ t, Family branch t → Code (product branch q t) :=
  ⟨fun ⟨u,h⟩ => no_maximum ⟨u,branch_code.greatest.mpr h⟩,
    ⟨annihilator _,rfl,fun _ h => h.product rfl⟩⟩

end Domain
end Dependent
end Hstar.Observation.Completion
