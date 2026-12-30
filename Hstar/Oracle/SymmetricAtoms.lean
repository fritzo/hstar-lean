module

import Hstar.Oracle.CompletedLimits
import Hstar.TopSplit
public import Hstar.A.CompletedPairs
import Hstar.Oracle.CompletedOrder

/-! # A commutative program cannot combine equality tests nontrivially
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
namespace Symmetric
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local infixl:70 " ◁ " => app

theorem split (f : Completion) :
    f ◁ TOP ◁ TOP = f ◁ TOP ◁ BOT ⊔ f ◁ BOT ◁ TOP := by
  approximate_completion
  exact Behavior.app_top_top _

def both (f p : Completion) := Completion.comp (C ◁ B ◁ p) (Completion.comp f p)

theorem both_at (f p x y : Completion) : both f p ◁ x ◁ y = f ◁ (p ◁ x) ◁ (p ◁ y) := by
  rw [both,comp_apply,tran_apply,comp_apply]
  exact comp_apply _ _ _

theorem collapse (f p : Completion)
    (e : f ◁ (p ◁ TOP) ◁ (p ◁ BOT) = f ◁ (p ◁ BOT) ◁ (p ◁ TOP)) :
    f ◁ (p ◁ TOP) ◁ (p ◁ TOP) = f ◁ (p ◁ TOP) ◁ (p ◁ BOT) := by
  have i := split (both f p)
  rwa [both_at,both_at,both_at,← e,sup_idem] at i

def SymmetricOnAtoms (eqn f : Completion) :=
  ∀ a b c d, f ◁ (eqn ◁ a ◁ b) ◁ (eqn ◁ c ◁ d) = f ◁ (eqn ◁ c ◁ d) ◁ (eqn ◁ a ◁ b)

def Computes (eqn f : Completion) (read : Completion → Prop) (op : Prop → Prop → Prop) :=
  ∀ a b c d, read (f ◁ (eqn ◁ a ◁ b) ◁ (eqn ◁ c ◁ d)) ↔ op (a = b) (c = d)

variable {eqn f : Completion} {read : Completion → Prop} {op : Prop → Prop → Prop}
variable (s : SymmetricOnAtoms eqn f) (m : Computes eqn f read op)
include s m

theorem forget (a : Completion) : op (a = TOP) (a = TOP) ↔ op (a = TOP) (a = BOT) := by
  have e := collapse f (eqn ◁ a) (s ..)
  rw [← m,← m,e]

theorem commute (a b c d : Completion) :
    op (a = b) (c = d) ↔ op (c = d) (a = b) := by
  rw [← m,← m,s]

theorem constant (P Q : Prop) : op P Q ↔ op True True := by
  have n : BOT ≠ TOP := fun e => Behavior.bot_ne_top (embedding.injective e)
  have i := forget s m TOP
  have j := forget s m BOT
  have k := commute s m TOP TOP BOT TOP
  simp only [eq_self,eq_false n,eq_false n.symm] at i j k
  by_cases p : P <;> by_cases q : Q <;> simp only [p,q,iff_self] <;> tauto

end Symmetric

end Flat

end Hstar.Observation.Completion.Reflection
