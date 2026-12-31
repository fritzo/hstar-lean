module

public import Hstar.Oracle.MealyCompile
public import Hstar.Oracle.VectorApproximation
import Hstar.Oracle.MealyCanonical

/-! # Every causal operation with finitely many residuals has one finite program for every length -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "I" => Term.identity
local notation "K" => Term.k

open Discovery.Cantor (letter letter_at)
open StreamOrder (bit)
variable {σ : Type} [Fintype σ]

def numeral : ℕ → Term
  | 0 => K
  | n+1 => cons ▹ I ▹ numeral n

theorem numeral_at (n) : value (numeral n) = size n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral,value_app,value_app,ih,size_succ]; rfl

def label (q : σ) := numeral (Fintype.equivFin σ q).val

def table (u : σ → Term) := slice (fun i =>
  if h : i < Fintype.card σ then u ((Fintype.equivFin σ).symm ⟨i,h⟩) else K) (Fintype.card σ)

theorem table_at (u : σ → Term) (q : σ) :
    value (table u) •ₐ value (label q) = value (u q) := by
  rw [table,label,numeral_at,slice_at,ite_eq_left (Fin.isLt _),dite_eq_left (Fin.isLt _)]
  simp

def tabulate (m : Machine σ) : Implementation m where
  code := label
  next b := table fun q => label (m.step q b)
  emit b := table fun q => letter (m.out q b)
  move q b := table_at _ _
  read q b := by rw [table_at]; exact congrArg embed (letter_at _)

theorem asArrow_eq {f g : Word → Word} {h : Causal f} {i : Causal g} (e : f = g) :
    asArrow f h = asArrow g i := by
  subst g
  rfl

theorem realize_finite {f : Word → Word} (h : Causal f) (i : (States f).Finite) :
    ∃ t : Term, Runs bit bit (value t) (asArrow f h) := by
  let inst := i.fintype
  have e : (canonical f).run (start f) = f := canonical_run h (start f)
  have j := (tabulate (canonical f)).correct (start f)
  rw [asArrow_eq (i := h) e] at j
  exact ⟨_,j⟩

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
