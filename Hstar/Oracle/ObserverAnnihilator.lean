module

public import Hstar.Oracle.AnnihilatorModel
public import Hstar.Oracle.ObserverCollection
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.SparseSeeds

/-! # Exact agreement with the annihilator comprehension formula -/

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
variable {X : Completion → Prop}

theorem name_iff : Names (generated X ⋅ BOT) (D ◆ p) ↔
    ∀ f, p ⋅ f = BOT ↔ Polar.vanish X f := by
  constructor
  · intro h g
    rw [← zero_bound,← h.zero,comp_apply,name_bot.zero]
    exact ⟨fun z => z.le,fun z => le_antisymm z (embed_bot_le _)⟩
  intro h
  apply ext_app
  intro g
  rw [comp_apply]
  by_cases i : g ≤ generated X ⋅ BOT
  · rw [annihilator_apply_of_le i,(h g).mpr (zero_bound.mp i)]
    exact name_bot.zero.mpr le_rfl
  rw [annihilator_apply_of_not_le i]
  exact name_bot.reject.mpr fun k => i
    (zero_bound.mpr ((h ..).mp (le_antisymm k (embed_bot_le _))))

theorem quantified (X : Completion → Prop) :
    Names (generated X ⋅ BOT) (D ◆ Polar.hull X) := name_iff.mpr (Polar.zero X)

open Reflection.Flat

theorem comprehension (h : Form q) (p e : Completion) :
    Holds (Annihilator.name q) (pair p e) ↔
    Names (generated (fun x => Holds q (pair x e)) ⋅ BOT) (D ◆ p) := by
  rw [Annihilator.name_at h,name_iff]

theorem canonical (h : Form q) (e : Completion) :
    ∃ r p, Code r ∧ Names (r ⋅ BOT) p ∧ Holds (Annihilator.name q) (pair p e) ∧
      (∀ f, f ≤ r ⋅ BOT ↔ ∀ x, Holds q (pair x e) → f ⋅ x = BOT) := by
  let X x := Holds q (pair x e)
  refine ⟨generated X,annihilator _,generated_code _,rfl,?_,fun _ => zero_bound⟩
  rw [Annihilator.name_at h]
  intro f
  rw [annihilator_apply_eq_bot,zero_bound]

end Domain
end Dependent
end Hstar.Observation.Completion
