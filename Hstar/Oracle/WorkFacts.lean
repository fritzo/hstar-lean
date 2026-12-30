module

import Hstar.Oracle.AnnihilatorClosed
public import Hstar.Oracle.FoldPairTransfer
import Hstar.Oracle.FoldPairModel

/-! # Signed ground facts and the model of the twelve annihilator clauses
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat Mixed
open DataTerms (value)
open Exchange (meaning validOrbit)
open Loop.Ground (conversion scott_decoder)

inductive Tag where
  | proof | form | valid | strict | closure | unique
  deriving DecidableEq, Repr

def Tag.read : Tag → Completion → Prop
  | .proof => meaning
  | .form => Form
  | .valid => fun p => Form p ∧ ∀ e, Flat.Holds p e
  | .strict => fun x => app x (value .bottom) = value .bottom
  | .closure => fun x => app (value .closure) x = x
  | .unique => UniqueFix

inductive Claim where
  | eq (x y : Term)
  | le (x y : Term)
  | nle (x y : Term)
  | yes (k : Tag) (x : Term)
  | no (k : Tag) (x : Term)
  deriving DecidableEq, Repr

def Claim.True : Claim → Prop
  | .eq x y => value x = value y
  | .le x y => value x ≤ value y
  | .nle x y => ¬ value x ≤ value y
  | .yes k x => k.read (value x)
  | .no k x => ¬ k.read (value x)

def inject : Mixed.Fact → Claim
  | .eq x y => .eq x y
  | .holds x => .yes .proof x

theorem inject_true (p : Mixed.Fact) : (inject p).True ↔ TrueIn meaning p := by
  cases p <;> rfl

/-- Check each individual rule even with premises supplied by other rules. -/
theorem reference (b : Bool) : Models meaning (FoldPair.vanish b) := by
  let l := library (FoldPair.zero b)
  have valid : Models meaning (lift l) := by
    apply model_lift (a := LocalData.tags Delta.alphabet) (LocalData.evaluate validOrbit)
      (fun _ => rfl)
    · exact fun _ _ h => (conversion scott_decoder _ _).mpr h
    · intro c k
      have d := List.all_eq_true.mp (FoldPair.shape b).2.2.1 c k
      simp only [FoldPair.small,Bool.and_eq_true,decide_eq_true_eq] at d
      exact d.1.2
    exact FoldPair.restore_list (xs := [Double.separation]) (a := Annihilator.collectRule)
      Annihilator.closed
  intro c i
  have e := i
  rw [FoldPair.vanish,Leibniz.extend] at e
  rcases List.mem_append.mp e with m | m
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    intro σ _
    exact FoldPair.vanish_sound (.fire i σ (fun _ j => by cases j))
  rcases List.mem_cons.mp m with rfl | m
  · exact Exchange.reflect_sound
  apply valid
  change c ∈ (Mixed.base ++ given Audit.Basis.law) ++ (FoldPair.zero b).map plain
  simp only [FoldPair.zero,List.map_append,List.map_cons,List.map_nil,
    List.mem_append,List.mem_cons,List.not_mem_nil] at m ⊢
  tauto

end Hstar.Observation.Completion.Reflection.Work
