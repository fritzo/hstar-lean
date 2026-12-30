module

public import Hstar.Oracle.OrbitStages
import Hstar.Oracle.OrbitData
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.LayerShape
import Hstar.Oracle.LayerSize
import Mathlib.Data.Set.Finite.Basic

/-! # Arithmetic in every infinite polynomial datatype with a guarded retraction
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer

open DataTerms Reflection.Finite Shallow
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Shape
variable (a : Shape) (f dec : Term)

/-- The sole data-dependent equation. It compares two closed programs
in the completion and has no external quantifier over the datatype. -/
def Checks :=
  let g := testTerm a.transformer f
  value (g ▹ (dec ◆ f)) = value (g ▹ Term.identity)

def data := carrier a.layer (value f)

theorem check_iff : a.Checks f dec ↔
    ∀ x ∈ a.layer (a.data f), app (value dec) (app (value f) x) = x := by
  dsimp only [Checks]
  rw [value_app,value_app,value_comp,value_test]
  exact roundTrip_iff (generated a.regular.mono _) a.regular
    (presents_arguments a.presents a.regular.mono _)

def alphabet : Alphabet where
  z := f ▹ a.ground
  s := f ◆ a.fill
  k := a.extract ◆ dec
  style := .fixed

variable {a f dec}

theorem run_mem (b : a.based) (f : Term) (n : ℕ) :
    run (app (value f) (value a.ground)) (comp (value f) (value a.fill)) n ∈ a.data f := by
  have c := (generated a.regular.mono (value f)).closed
  induction n with
  | zero => exact c ⟨_,a.ground_mem b _,rfl⟩
  | succ n ih =>
    rw [run,comp_apply]
    exact c ⟨_,a.fill_mem ih,rfl⟩

theorem Checks.valid (h : a.Checks f dec) (b : a.based) (r : a.recursive) :
    (a.alphabet f dec).OrbitValid := by
  have u := (check_iff ..).mp h
  refine ⟨OrbitSplit.iff_points.mpr ?_,fun e => False.elim e⟩
  simp only [alphabet,value_app,value_comp]
  constructor
  · rw [comp_apply,u _ (a.ground_mem b _),a.extract_ground b]
  intro n
  have m := a.fill_mem (run_mem b f n)
  rw [comp_apply,comp_apply,u _ m,a.extract_fill r]

theorem Checks.infinite_iff (h : a.Checks f dec) :
    (a.data f).Infinite ↔ a.based ∧ a.recursive := by
  refine ⟨necessary,fun ⟨b,r⟩ => ?_⟩
  have i := (h.valid b r).toOrbitSplit.injective
  simp only [alphabet,value_comp,value_app] at i
  refine (Set.infinite_range_of_injective i).mono ?_
  rintro _ ⟨n,rfl⟩
  exact run_mem b f n

theorem Checks.of_infinite (h : a.Checks f dec) (d : (a.data f).Infinite) :
    (a.alphabet f dec).OrbitValid :=
  (h.infinite_iff.mp d).elim h.valid

end Shape

end Hstar.Observation.Completion.Generation.Layer
