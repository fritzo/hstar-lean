module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.FiniteAlphabet
import Hstar.Oracle.DiagonalGuard

/-! # A direct recursive diagonal for a split orbit
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)

noncomputable def nextProbe (k : Completion) :=
  comp (comp (Orbit.shift k) (app DataPrograms.dispatch (Splits.probe k 0)))
    (app B (Small.previous k))

noncomputable def fixedTest (k : Completion) := app Y (nextProbe k)

theorem fixed_at (k x : Completion) :
    app (fixedTest k) x = app (Splits.inspect k (Splits.probe k 0)
      (comp (Small.previous k) (fixedTest k))) x := by
  have fix : fixedTest k = app (nextProbe k) (fixedTest k) := by
    unfold fixedTest
    approximate_completion
    rw [Behavior.leastFixedPoint_apply,← Behavior.fixed_unfold]
  conv_lhs => rw [fix]
  rw [nextProbe,comp_apply,comp_apply,Orbit.shift_at,DataPrograms.dispatch_at,
    Splits.inspect,comp_apply]
  rfl

theorem fixed_probe {z s k : Completion} (h : Splits z s k) (n : ℕ) :
    app (fixedTest k) (run z s n) = Splits.probe k n := by
  induction n with
  | zero => rw [run,fixed_at,h.inspect_seed]
  | succ n ih =>
    rw [run,fixed_at,h.inspect_next,comp_apply,ih]
    apply ext_app
    intro x
    rw [Small.previous_at]
    rfl

theorem fixed_recognize {z s k : Completion} (h : Splits z s k) (x : Completion) :
    select (orbit z s) (app (fixedTest k) x) = app box x ↔ Data z s x := by
  apply recognize (orbit_enumerates z s)
  rintro _ ⟨n,rfl⟩
  rw [fixed_probe h,← compare_at h]
  exact compare_diagonal h _ ⟨n,rfl⟩

def Alphabet.fixedTerm (a : Alphabet) :=
  let u := shift a.k ◆ (dispatch ▹ (DataTerms.cases .identity .bottom ◆ a.k))
  Term.leastFixedPoint ▹ (u ◆ (Term.b ▹ a.prev))

theorem value_fixed (a : Alphabet) : value a.fixedTerm = fixedTest (value a.k) := by
  simp only [Alphabet.fixedTerm,value_app,value_comp,value_bot,value_prev,shift,DataTerms.cases]
  rfl

end Hstar.Observation.Completion.Reflection.Finite
