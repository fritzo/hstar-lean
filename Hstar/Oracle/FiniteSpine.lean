module

import Hstar.Oracle.SequentTranslation
public import Hstar.Oracle.FiniteSequent
import Hstar.Oracle.FiniteAdequacy
import Hstar.Oracle.FiniteSemantics

/-! # Changing the alphabet and extracting a finite conclusion
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Sequent
open Power (Ctx Pred)
variable {a : Alphabet}

def spine (x l : Term) : Alphabet where
  z := Term.inl ▹ x
  s := ((Term.b ▹ Term.k) ◆ Term.pair) ▹ l
  k := DataTerms.cases (Term.k ▹ Term.k) (Term.k ▹ Term.inr)

theorem spine_valid (x l : Term) : (spine x l).Valid := by
  refine ⟨?_,fun e => False.elim e⟩
  simp only [spine,DataTerms.cases,value_comp,value_app]
  exact Splits.tree (value x) (value l)

theorem spine_consistent (x l : Term) :
    let t := spine x l
    ¬ Proves t (trivialQ (Program t)) (absurdQ (Program t)) :=
  consistent (spine_valid x l)

theorem constant_failure (z dec : Term) :
    let t : Alphabet := { z, s := Term.k ▹ z, k := dec }
    Proves t (trivialQ (Program t)) (absurdQ (Program t)) := by
  let t : Alphabet := { z, s := Term.k ▹ z, k := dec }
  let b := Sequent.basis (Program t)
  have e : b.dot b.inr b.i = b.zeroT := b.right _
  have c := Sequent.rules (code t t.prev) (guardCell t)
  have m := c.apart (recursion t) b.i
  rw [e] at m
  exact c.trans (c.identity _ _) m

def output (a : Alphabet) {Γ : Ctx} (p : Pred Γ) :=
  (Sequent.language (guardCell a)).translate p

theorem finite_translation (h : a.Valid) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    ∃ t : Term, Proves a (context (guardCell a) Γ) ⟨(output a p).rank,code a t⟩ ∧
      ∀ e ρ, Splits.Matches (value a.z) (value a.s) (value a.k) e ρ →
        (Holds (output a p).rank (app (value t) e) ↔ Power.eval ρ p) := by
  obtain ⟨t,ht⟩ := Quotient.exists_rep (output a p).body
  change code a t = (output a p).body at ht
  refine ⟨t,by rw [ht]; exact full a d,fun e ρ he => ?_⟩
  rw [← run_code h,ht]
  exact exact_output h p he

end Hstar.Observation.Completion.Reflection.Finite
