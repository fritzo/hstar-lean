module

public import Hstar.Oracle.VectorReadout
public import Hstar.Oracle.PresentedBits
public import Hstar.Oracle.BinaryReadings
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ChoicesCorners
import Hstar.Oracle.VectorApproximation

/-! # Higher-order testing fails even for a type with finite inputs and outputs at each length -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "TOP" => embed (Top.top : Behavior)

open StreamOrder (bit bit_separated)
open Relabel.Cover

def operators := sections lengths (familyMaps (vectors bits) (vectors bits))

def operatorType : Equation operators := mapType (e := bit) (d := bit) boolean boolean.toEquation

theorem typed (f : Completion) : f ∈ operators ↔ ∃ F, Runs bit bit f F :=
  (operatorType.atPoint _).trans (checked (e := bit) (d := bit) boolean boolean.toEquation f)

def readBit (n : ℕ) := value C •ₐ value I •ₐ size n ○ value project

theorem read_all : ∃ s : Completion → ℕ → Bool,
    Bits operators s readBit ∧ ∀ a, ∃ f ∈ operators, s f = a := by
  have e (f) : ∃ t, f ∈ operators → Spells t (value project •ₐ f) := by
    by_cases h : f ∈ operators
    · obtain ⟨F,k⟩ := (typed _).mp h
      exact ⟨_, fun _ => reads k⟩
    exact ⟨fun _ => false,fun i => (h i).elim⟩
  choose s k using e
  refine ⟨s,?_,?_⟩
  · intro f i n
    rw [readBit,comp_apply,vc,vi]
    exact k f i n
  intro a
  let u := realize (repeats a)
  have j : u ∈ operators := (typed _).mpr ⟨_,realizes _⟩
  refine ⟨u,j,?_⟩
  funext n
  exact bit_separated.injective ((k _ j n).symm.trans (recover (realizes (repeats a)) n))

theorem no_check : ¬ Checks operators (· = TOP) := by
  obtain ⟨s,h,u⟩ := read_all
  exact no_bits h u rfl Choices.extremes

theorem no_observer (r : Completion) : ¬ TraceTest.Observes operators r := by
  intro h
  apply no_check
  refine ⟨value K •ₐ (r •ₐ (value K •ₐ TOP)),r,fun f => ?_⟩
  rw [vk,h _ _]
  exact forall_congr' fun x => forall_congr' fun _ => by
    rw [vk]
    exact ⟨fun k => k.ge,fun k => le_antisymm (le_embed_top _) k⟩

end Hstar.Observation.Completion.ScottData.LeanVec
