module

public import Hstar.Oracle.WorkLogic
public import Hstar.Oracle.FoldPairModel
import Hstar.Oracle.SingleBasis
import Hstar.Oracle.AnnihilatorReplay

/-! # The positive arithmetic rules remain available after arbitrary signed steps
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat UnaryHorn Sequent Shallow
open Delta (alphabet code red Program Plain)
open Loop.Ground (scott conversion scott_decoder)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => Sequent.basis Program
local notation "C" => Sequent.basis Plain
local notation "A" => LocalData.tags alphabet
variable {s : Bundle} {b : Bool} (d : core b ⊆ s)

def available (s : Bundle) (_ : Unit) (p : Program) :=
  ∃ x, code x = p ∧ Proves s (proves x)

include d

theorem equations {x y : Term} (h : code x = code y) : Proves s (.eq x y) := by
  apply embed d (f := .eq x y)
  apply (FoldPair.order b _).mpr
  apply (FoldPair.write _ _).mpr
  have e : Congruence (Mixed.library (FoldPair.zero b)).equalities x y :=
    (conversion scott_decoder ..).mp h
  exact (Mixed.of_equation (l := Mixed.library (FoldPair.zero b)) e).weaken
    (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem available_iff (x : Term) : available s () (code x) ↔ Proves s (proves x) := by
  refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,e,h⟩
  exact .yes h (equations d e)

theorem inside {c : Clause Unit} (i : c ∈ FoldPair.zero b) :
    raw (Mixed.plain c) ∈ s := by
  apply d
  apply List.mem_map_of_mem
  unfold FoldPair.vanish Leibniz.extend
  apply List.mem_append_right
  apply List.Mem.tail
  apply List.mem_append_right
  apply List.mem_map_of_mem
  rcases List.mem_cons.mp i with rfl|i
  · exact List.mem_append_right _ (.head _)
  exact List.mem_append_left _ i

theorem available_closed : Closed (FoldPair.zero b) (available s) := by
  intro c m ρ hs
  obtain ⟨σ,rfl⟩ : ∃ σ, ρ = Reflection.Finite.code A ∘ σ :=
    ⟨fun i => (ρ i).out,funext fun i => (Quotient.out_eq (ρ i)).symm⟩
  refine ⟨_,(Mixed.read_at A σ c.output).symm,?_⟩
  apply Proves.fire (inside d m) σ
  intro p hp
  obtain ⟨q,t,rfl⟩ := List.mem_map.mp hp
  have j := List.forall_iff_forall_mem.mp hs q t
  cases q with
  | fact k x =>
    cases k
    change available s () (UnaryHorn.read (Reflection.Finite.code A ∘ σ) x) at j
    rw [Mixed.read_at] at j
    exact (available_iff d _).mp j
  | eq x y =>
    change UnaryHorn.read (Reflection.Finite.code A ∘ σ) x =
      UnaryHorn.read (Reflection.Finite.code A ∘ σ) y at j
    rw [Mixed.read_at,Mixed.read_at] at j
    exact equations d j

theorem recovered : Closed (Single.core Annihilator.collectRule) (available s) :=
  FoldPair.recover (fun _ i => available_closed d _ (.tail _ i))

theorem original : Closed Annihilator.rules (available s) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|m
  · exact available_closed d _ (.head _)
  exact Single.recover (recovered d) c m

theorem reads : Annihilator.Core alphabet (Raw.relation (available s)) :=
  Annihilator.read (original d) red.computes

theorem entails (p q : Term) :
    Proves s (seq p q) ↔ Raw.relation (available s) (code p) (code q) :=
  (available_iff d (push p q)).symm

theorem universal_pull {z : Term} (i : Proves s (proves z)) (x : Term) :
    Proves s (proves (z ◆ x)) := by
  have a : Closed Single.logic (available s) :=
    fun _ m => recovered d _ (List.mem_append_left _ (.tail _ m))
  exact (available_iff d _).mp
    (Single.action a (code x) (code z) ((available_iff d z).mpr i))

end Hstar.Observation.Completion.Reflection.Work
