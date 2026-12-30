module

public import Hstar.Oracle.MaskOrbit
public import Hstar.Oracle.RankFoldLibrary

/-! # Arithmetic proofs on the Boolean center's singletons
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace RankFold.Clauses
open Reflection.Finite (Alphabet)
open Seeded.Ground
open Power (Ctx Env)
open UnaryHorn (Congruence Library)
local infixl:70 " ▹ " => Term.app

def orbitPairs (a : Alphabet) := (a.k ▹ a.z,Term.k) :: pairs a

theorem lists_orbit (a : Alphabet) : Lists (orbitPairs a) (withSeed a) := by
  intro x y
  rw [orbitPairs,List.mem_cons,mem_pairs]
  simp only [withSeed,Seeded.Ground.equations,Audit.recorded,Feedback.Log.addEq,List.mem_cons]
  tauto

def orbitLibrary (a : Alphabet) : Library Unit :=
  ⟨instances (orbitPairs a),byData (setup a)⟩

theorem orbit_lengths (a : Alphabet) :
    (orbitLibrary a).equalities.length = 15 ∧ (orbitLibrary a).clauses.length = 13 :=
  ⟨rfl,rfl⟩

theorem orbit_source {a : Alphabet} (h : a.OrbitValid) {Γ : Ctx} (p : Power.Source.Formula Γ) :
    let goal := (orbitLibrary a).Derives () (LocalData.target (setup a) p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  simp only [UnaryHorn.Library.Derives,orbitLibrary,congruence_of (lists_orbit a)]
  exact source (RankFold.general h) p

/-- The data range is the singletons. The set sort still uses zeros on this range. -/
theorem singletons {Γ : Ctx} (p : Power.Source.Formula Γ) :
    let a := MaskStream.alphabet
    let goal := (orbitLibrary a).Derives () (LocalData.target (setup a) p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  orbit_source MaskStream.valid p

end RankFold.Clauses

end Hstar.Observation.Completion.Reflection
