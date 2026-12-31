module

public import Hstar.KernelQuote.Observations
import Hstar.KernelQuote.Numbering
import Hstar.KernelQuote.Search

/-! # Normalize a successful observation to the first projection -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ◇ " => Observation.Behavior.app

open PartrecCompiler

/-- Success is normalized to the first projection. Failure is divergence. -/
def Marks (P : Prop) (b : Behavior) := (P → b = val .k) ∧ (¬P → b = ⊥)

theorem normalized_machine {R : ℕ → Prop} (h : REPred R) :
    ∃ c : Nat.Partrec.Code, ∀ n, Marks (R n) (compile c ◇ num n) := by
  unfold REPred at h
  obtain ⟨c,e⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (h.map (Computable.const (0 : ℕ)).to₂))
  refine ⟨c,fun n => ?_⟩
  rw [compile_spec]
  constructor
  · intro h
    have a : c.eval n = Part.some 0 := by
      rw [e]
      exact Part.ext fun y => by simp [h,eq_comm]
    rw [a,natCode_val_some]
    rfl
  intro h
  apply natCode.val_of_not_dom
  rw [e]
  simp [Part.dom_iff_mem,h]

theorem marker {α : Type} (c : Codec α) {P : α → Prop} (h : EnumerableOn c.term P) :
    ∃ f : Term, ∀ x, Marks (P x) (val f ◇ val (c.term x)) := by
  obtain ⟨R,r,k⟩ := h
  obtain ⟨m,e⟩ := normalized_machine r
  refine ⟨(termOf (compile m)).comp (termOf Numbering.read),fun x => ?_⟩
  rw [comp_apply,denote_termOf,denote_termOf,← k]
  change Marks _ (compile m ◇ (Numbering.read ◇ quoteTree (c.put x)))
  rw [Numbering.read_tree]
  exact e _

end Hstar.KernelQuote
