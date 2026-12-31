module

import Hstar.Oracle.StreamAnalytic
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.StreamReflection
import Hstar.Oracle.CompletedOrder
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Hstar.Oracle.ProjectiveStreams

/-! # A coanalytic set without existential equation witnesses -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local notation "S" => embed (Algebra.denote Term.s)
open StreamOrder MeasureTheory
open PartrecCompiler (num)
local notation "G" => embed natGuard
local notation "letters" => (fun i => embed (num i))

/-- No uniform real witness for the positive diagonal, including on canonical names.
The parameter set is Baire space, the space of streams of natural numbers. -/
theorem diagonal :
    ∃ U : Set (ℕ → ℕ), AnalyticSet Uᶜ ∧ ¬ AnalyticSet U := by
  obtain ⟨d,read,onto,decode⟩ := witness_decoder
  let norm := fun s => G •ₐ table letters s
  let U := {s | Reflection.Holds 1 (read s •ₐ norm s)}
  have good : AtLevel letters 0 U := by
    refine ⟨S •ₐ d •ₐ G, fun s x hx => ?_⟩
    have e : G •ₐ x = norm s := (guard_eq _ _).mpr fun i =>
      (hx i).trans (names_table letters s i).symm
    rw [subs_apply,decode _ _ hx,e]
    rfl
  refine ⟨U,(reflected_iff num_separated U).mp good,?_⟩
  intro i
  obtain ⟨f,hf⟩ := (reflected_iff num_separated Uᶜ).mpr (by rwa [compl_compl])
  obtain ⟨s,rfl⟩ := onto f
  have h : Names letters s (norm s) :=
    fun j => (natGuard_num _ j).trans (names_table letters s j)
  exact not_iff_self (hf s _ h)

end Hstar.Observation.Completion.Discovery
