module

public import Hstar.Oracle.SingletonMaximum
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverAlgebra
import Hstar.Oracle.SparseSeeds

/-! # A finite order test for the universe itself -/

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
open Sparse
open DataTerms (value value_app value_comp value_bot)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ∙ " => Term.comp
local notation "M" => (E ⋅ I ◆ U)

local notation "Z" => (E ⋅ BOT ◆ U)

theorem empty_at (r : Completion) : Z ⋅ r = U ⋅ r ⋅ BOT := by
  rw [comp_apply,evaluate_at]

theorem empty_iff : f ≤ Z ↔ ∀ x, f ⋅ single x ⋅ x = BOT := by
  constructor
  · intro i x
    have e := app_mono (app_mono i (le_refl (single x))) (le_refl x)
    rw [empty_at,member_U.mpr (single_code _),(single_iff.mpr rfl).1] at e
    exact le_antisymm e (embed_bot_le _)
  intro i
  apply le_of_app_le; intro r
  rw [empty_at,(classify_code _).upper]
  intro x k
  rw [bot_apply]
  have j := (least_U (single_code _)).mp (((classify_code _).single_le).mpr k)
  exact (app_mono (app_mono le_rfl j) le_rfl).trans_eq (i x)

theorem factor : f ≤ U ↔ Z ◆ f ≤ Z ∧ M ◆ f ≤ M := by
  rw [universe_iff,empty_iff,maximum_iff,← forall_and]
  apply forall_congr'
  intro x
  rw [comp_apply Z,comp_apply M,empty_at,maximum_at,← least_U (single_code _),
    (classify_code _).single_le]
  have e : x ≤ U ⋅ (f ⋅ single x) ⋅ I ⋅ x :=
    (identity_apply _).ge.trans (app_mono (extensive (classify_code _).closed _) le_rfl)
  exact and_congr_right fun _ => ⟨fun h => h.le,fun h => le_antisymm h e⟩

namespace Spell
def emptyName := Term.div ∙ singles ∙ (Term.c ▹ Term.s ▹ readKey)

theorem empty_name : Names Z (value emptyName) := by
  let t := C ⋅ S ⋅ value readKey
  have k (f : Completion) : value singles ⋅ (t ⋅ f) ≤ BOT ↔ f ≤ Z := by
    rw [singles_iff,empty_iff]
    apply forall_congr'; intro x
    dsimp only [t]
    rw [tran_apply,subs_apply,readKey_at,read_single]
    exact ⟨fun i => le_antisymm i (embed_bot_le _),fun i => i.le⟩
  apply ext_app; intro f
  have h : value emptyName = D ◆ value singles ◆ t := by
    simp only [emptyName,value_comp,value_app]; rfl
  rw [h,comp_apply,comp_apply]
  by_cases i : f ≤ Z
  · rw [annihilator_apply_of_le i]
    exact name_bot.zero.mpr ((k _).mpr i)
  rw [annihilator_apply_of_not_le i]
  exact name_bot.reject.mpr (mt (k _).mp i)

def column (x : Term) := (Term.c ▹ Term.identity ▹ x) ∙ classifier

def universeName := Term.j ▹ (emptyName ∙ (.b ▹ column .bottom))
  ▹ (maximumName ∙ (.b ▹ column .identity))

theorem universe_name : Names U (value universeName) := by
  have v : value universeName = value emptyName ◆ (B ⋅ Z) ⊔ value maximumName ◆ (B ⋅ M) := by
    simp only [universeName,column,value_app,value_comp,classifier_value,value_bot]
    exact j_apply ..
  apply ext_app; intro f
  rw [v,sup_app,comp_apply,comp_apply]
  change value emptyName ⋅ (Z ◆ f) ⊔ value maximumName ⋅ (M ◆ f) = _
  by_cases i : f ≤ U
  · rw [annihilator_apply_of_le i,empty_name.zero.mpr (factor.mp i).1,
      maximum_name.zero.mpr (factor.mp i).2,sup_idem]
  rw [annihilator_apply_of_not_le i]
  apply le_antisymm (le_embed_top _)
  by_cases j : Z ◆ f ≤ Z
  · exact (maximum_name.reject.mpr (fun k => i (factor.mpr ⟨j,k⟩))).ge.trans le_sup_right
  exact (empty_name.reject.mpr j).ge.trans le_sup_left

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
