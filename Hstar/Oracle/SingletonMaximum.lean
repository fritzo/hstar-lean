module

public import Hstar.Oracle.ObserverUniverse
public import Hstar.Oracle.SingletonBinder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverAlgebra
import Hstar.Oracle.SparseSeeds

/-! # Checking polymorphic decrease on singletons and naming its greatest solution -/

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


theorem maximum_at (r : Completion) : M ⋅ r = U ⋅ r ⋅ I := by
  rw [comp_apply,evaluate_at]

theorem maximum_iff : f ≤ M ↔ ∀ x, f ⋅ single x ⋅ x ≤ x := by
  constructor
  · intro i x
    have e := app_mono (app_mono i (le_refl (single x))) (le_refl x)
    rwa [maximum_at,member_U.mpr (single_code _),(single_iff.mpr rfl).2] at e
  intro i
  apply le_of_app_le; intro r
  rw [maximum_at,(classify_code _).upper]
  intro x k
  rw [identity_apply]
  have j := (least_U (single_code _)).mp (((classify_code _).single_le).mpr k)
  exact (app_mono (app_mono le_rfl j) le_rfl).trans (i x)

theorem universe_iff : f ≤ U ↔ ∀ x, f ⋅ single x ≤ single x := by
  constructor
  · intro i x
    exact (app_mono i le_rfl).trans_eq (member_U.mpr (single_code _))
  intro i
  apply le_of_app_le; intro r
  apply le_of_app_le; intro g
  rw [(classify_code _).upper]
  intro x k
  have j := (least_U (single_code _)).mp (((classify_code _).single_le).mpr k)
  exact at_single.mp ((app_mono (app_mono le_rfl j) le_rfl).trans (app_mono (i _) le_rfl))

namespace Spell

def diagonal := (Term.s ▹ (Term.c ▹ Term.identity ▹ Term.bottom)) ∙
  (Term.c ▹ Term.s ▹ readKey)

theorem diagonal_at (f x : Completion) :
    value diagonal ⋅ f ⋅ single x = annihilator x ⋅ (f ⋅ single x ⋅ x) := by
  have h : value diagonal = S ⋅ (E ⋅ BOT) ◆ C ⋅ S ⋅ value readKey := by
    simp only [diagonal,value_comp,value_app,value_bot]
    rfl
  rw [h,comp_apply,tran_apply,subs_apply,subs_apply,evaluate_at,dual_single,readKey_at,read_single]

def maximumName := Term.div ∙ singles ∙ diagonal

theorem maximum_name : Names M (value maximumName) := by
  have k (f : Completion) : value singles ⋅ (value diagonal ⋅ f) ≤ BOT ↔ f ≤ M := by
    rw [singles_iff,maximum_iff]
    apply forall_congr'; intro x
    rw [diagonal_at]
    exact ⟨fun i => annihilator_apply_eq_bot.mp (le_antisymm i (embed_bot_le _)),
      fun i => (annihilator_apply_eq_bot.mpr i).le⟩
  apply ext_app; intro f
  have h : value maximumName = D ◆ value singles ◆ value diagonal := by
    rw [maximumName,value_comp,value_comp]; rfl
  rw [h,comp_apply,comp_apply]
  by_cases i : f ≤ M
  · rw [annihilator_apply_of_le i]
    exact name_bot.zero.mpr ((k _).mpr i)
  rw [annihilator_apply_of_not_le i]
  exact name_bot.reject.mpr (mt (k _).mp i)

end Spell
end Domain
end Dependent
end Hstar.Observation.Completion
