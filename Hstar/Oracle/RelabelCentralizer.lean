module

public import Hstar.Oracle.RelabelInternal
public import Hstar.Oracle.RelabelCode
import Hstar.Oracle.TraceTest
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # The commutant of two output substitutions is exactly all input substitutions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
open DataTerms (value value_app)

open Reflection
open Formal (first second pointwise)
open TraceTest (pre blue)

theorem square_comp {u p q : Completion} (i : Square u p) (j : Square u q) :
    Square u (p ○ q) := by
  apply square_iff.mpr
  intro x
  have assoc (y : Completion) : (p ○ q) ○ y = p ○ q ○ y :=
    ext_app fun z => by simp only [comp_apply]
  rw [assoc,assoc,square_iff.mp i,square_iff.mp j]

theorem pre_square (r p : Completion) : Square (C •ₐ B •ₐ r) p := by
  apply square_iff.mpr
  intro x
  rw [pre,pre]
  apply ext_app
  intro z
  simp only [comp_apply]

theorem centralizer (u : Completion) :
    Square u (value push) ∧ Square u (value dispatch) ↔ u = C •ₐ B •ₐ (u •ₐ I) := by
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨l,r,c,d⟩ := generate (a := first) (b := second) (c := pointwise first second)
      (d := seed) (Square u) (fun _ _ => square_comp) s t
    exact Internal.identify ⟨l,r,c,d⟩
  intro j
  rw [j]
  exact ⟨pre_square ..,pre_square ..⟩

theorem exact (u : Completion) :
    Square u (value push) ∧ Square u (value dispatch) ↔
      ∃! r, ∀ f, u •ₐ f = f ○ r := by
  rw [centralizer]
  refine ⟨fun k => ⟨u •ₐ I,fun f => (congrArg (fun q => q •ₐ f) k).trans (pre ..),?_⟩,?_⟩
  · intro r kr
    rw [kr]
    exact ext_app fun x => by rw [comp_apply,identity_apply]
  rintro ⟨r,k,_⟩
  apply ext_app
  intro f
  rw [pre,k,k]
  exact ext_app fun x => by simp only [comp_apply,identity_apply]

end Hstar.Observation.Completion.Relabel
