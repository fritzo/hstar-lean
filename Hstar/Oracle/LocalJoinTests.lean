module

public import Hstar.Oracle.EnvelopeTerms
public import Hstar.Oracle.FlatWitness
import Hstar.Oracle.LoopAgreement
import Hstar.Oracle.CompletedLimits

/-! # Reading the local equations on arbitrary completed points
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Shallow
namespace LocalJoin
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open DataTerms (value)
open Semantic (neg imp form_imp holds_imp)
local infixl:70 " ◁ " => app
local notation "H" => concrete.hd
local notation "T" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)
local notation "M" => concrete.atom
local notation "R" => concrete.all
local infixr:60 " ◆ " => concrete.dot

def key := M (value Hull.select) (K ◁ K)
def check := M (value Hull.inspect) (value Hull.look)

theorem key_at (z x p e : Completion) :
    Holds key (pair z (pair x (pair p e))) ↔ x ◁ (H ◁ z) ◁ (T ◁ z) = K := by
  let _ := Loop.algebra
  let u := pair z (pair x (pair p e))
  have i := Hull.select_at u
  simp only [Loop.denote,Merge.value_first,Merge.value_second] at i
  change value Hull.select ◁ u = _ at i
  simp only [u,show Algebra.app = app from rfl,hd_pair,tl_pair] at i
  rw [key,holds_atom,i,k_apply]

theorem check_at (y z x p e : Completion) :
    Holds check (pair y (pair z (pair x (pair p e)))) ↔
    ∀ f, y ◁ (H ◁ z) ◁ (T ◁ z) ◁ (f ◁ y) ◁ (f ◁ x) = f ◁ x := by
  let _ := Loop.algebra
  let u := pair y (pair z (pair x (pair p e)))
  have j (f : Completion) : value Hull.inspect ◁ u ◁ f = value Hull.look ◁ u ◁ f ↔
      y ◁ (H ◁ z) ◁ (T ◁ z) ◁ (f ◁ y) ◁ (f ◁ x) = f ◁ x := by
    have h := Hull.inspect_at u f
    have i := Hull.look_at u f
    simp only [u,Loop.denote,show Algebra.app = app from rfl,Merge.value_first,
      Merge.value_second,hd_pair,tl_pair] at h i
    rw [show u = pair y _ from rfl,h,i]
  rw [check,holds_atom]
  exact ⟨fun i f => (j f).mp (congrArg (fun t => app t f) i),fun h => ext_app fun f => (j f).mpr (h f)⟩

def allQ (p : Completion) := R (neg p)
theorem form_univ {p : Completion} (h : Form p) : Form (allQ p) := h.neg.all

theorem holds_univ {p : Completion} (h : Form p) (e : Completion) :
    Holds (allQ p) e ↔ ∀ x, Holds p (pair x e) := by
  rw [allQ,holds_all h.neg.all]
  simp only [holds_neg h,not_not]

end LocalJoin

end Flat

end Hstar.Observation.Completion.Reflection
