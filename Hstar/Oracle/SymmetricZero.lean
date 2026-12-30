module

public import Hstar.Oracle.SymmetricAtoms
import Hstar.Oracle.ChoicesCorners
import Hstar.Oracle.CompletedOrder

/-! # Exactly the symmetric truth tables on tests for the least program
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
namespace Symmetric
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "J" => embed (Algebra.denote Term.j)
local infixl:70 " ◁ " => app

/-- Allow an arbitrary external decoder for the result. -/
def ZeroTable (op : Prop → Prop → Prop) : Prop :=
  ∃ (f : Completion) (read : Completion → Prop),
    (∀ x y, f ◁ x ◁ y = f ◁ y ◁ x) ∧
    ∀ x y, read (f ◁ x ◁ y) ↔ op (x = BOT) (y = BOT)

def OnMeet (op : Prop → Prop → Prop) :=
  ∀ P Q : Prop, op P Q ↔ op (P ∧ Q) (P ∧ Q)

theorem zero_join (x y : Completion) : J ◁ x ◁ y = BOT ↔ x = BOT ∧ y = BOT := by
  rw [j_apply]
  constructor
  · intro i
    exact ⟨le_antisymm (le_sup_left.trans_eq i) (embed_bot_le _),
      le_antisymm (le_sup_right.trans_eq i) (embed_bot_le _)⟩
  rintro ⟨rfl,rfl⟩
  rw [sup_idem]

theorem zero_exact (op : Prop → Prop → Prop) : ZeroTable op ↔ OnMeet op := by
  constructor
  · rintro ⟨f,read,s,m⟩ P Q
    have e := split f
    rw [s BOT TOP,sup_idem] at e
    have u : op (TOP = BOT) (TOP = BOT) ↔ op (TOP = BOT) (BOT = BOT) := by
      rw [← m,← m,e]
    have v : op (TOP = BOT) (TOP = BOT) ↔ op (BOT = BOT) (TOP = BOT) := by
      rw [← m,← m,e,s TOP BOT]
    simp only [eq_self,eq_false Choices.extremes.symm] at u v
    by_cases p : P <;> by_cases q : Q <;> simp only [p,q,true_and,false_and] <;> tauto
  intro h
  refine ⟨J,fun z => op (z = BOT) (z = BOT),fun x y => ?_,fun x y => ?_⟩
  · rw [j_apply,j_apply,sup_comm]
  dsimp only
  rw [zero_join]
  exact (h _ _).symm

theorem no_and {eqn f : Completion} {read : Completion → Prop} (s : SymmetricOnAtoms eqn f) :
    ¬ Computes eqn f read And := by
  intro m
  exact ((constant s m False False).mpr ⟨trivial,trivial⟩).1

end Symmetric

end Flat

end Hstar.Observation.Completion.Reflection
