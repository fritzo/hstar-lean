module

public import Hstar.Oracle.WorkLogic
import Hstar.Oracle.WorkAvailable

/-! # Admissibility uniformly over all extensions implies model validity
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

def Fires (s : Bundle) (r : Rule) := r.inputs.Forall (Proves s) → Proves s r.output
def Admits (w : Bundle) :=
  ∀ {s : Bundle} {b : Bool}, core b ⊆ s → ∀ c ∈ w, ∀ σ, Fires s (c σ)

def assume (p : Claim) := ground ⟨[],p⟩

theorem assumed {l : List Claim} (i : l.Forall Claim.True) :
    Certified (l.map assume) := by
  intro c m σ _
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp m
  exact List.forall_iff_forall_mem.mp i p j

theorem Admits.certified {w : Bundle} (h : Admits w) : Certified w := by
  intro c m σ i
  let l := (c σ).inputs
  let t := core false ++ l.map assume
  have k : core false ⊆ t := fun _ j => List.mem_append_left _ j
  have a : l.Forall (Proves t) := by
    apply List.forall_iff_forall_mem.mpr
    intro x j
    have q : assume x ∈ t := List.mem_append_right _ (List.mem_map_of_mem j)
    exact Proves.fire q σ (fun _ u => by cases u)
  exact (h k c m σ a).sound ((core_certified false).append (assumed i))

theorem Admits.append {u w : Bundle} (h : Admits w) (i : Admits u) :
    Admits (w ++ u) := by
  intro s b d c j
  exact (List.mem_append.mp j).elim (h d c) (i d c)

include d

theorem test (x y : Term) : Proves s (ok (atom x y)) :=
  (entails d _ _).mpr ((reads d).test (code x) (code y))

theorem reflexive (p x : Term) (i : Proves s (ok p)) : Proves s (seq p (atom x x)) :=
  (entails d _ _).mpr ((reads d).identity ((entails d p p).mp i) (code x))

omit d

theorem direct_admissible : Admits direct := by
  intro s b d c i σ
  simp only [direct,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl
  · exact fun h => universal_pull d h (σ 1)
  · exact fun _ => test d (σ 0) (σ 1)
  exact reflexive d (σ 0) (σ 1)

theorem classical_admissible : Admits classicalRules := by
  intro s b d c i σ
  simp only [classicalRules,List.mem_cons,List.not_mem_nil,or_false] at i
  have h := reads d
  have t := (entails d (σ 0) (σ 0)).mp
  rcases i with rfl|rfl|rfl
  · exact fun j => (entails d _ _).mpr (h.stable (t j))
  · exact fun j => (entails d _ _).mpr (h.replace (t j))
  exact fun j => (entails d _ _).mpr (h.form (t j))

end Hstar.Observation.Completion.Reflection.Work
