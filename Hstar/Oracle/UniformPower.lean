module

public import Hstar.Oracle.VectorLength
import Hstar.Oracle.CompletedOrder

/-! # One program observes exactly the states after any specified number of actions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "C" => Term.c
local notation "B" => Term.b
local notation "L" => (Term.app Term.c Term.b)

open TraceTest (Observes)

def after (X : Set Completion) (d e : Completion) : ℕ → Set Completion
  | 0 => {e}
  | n+1 => {z | ∃ a ∈ X, ∃ t ∈ after X d e n, z = d •ₐ a •ₐ t}

def raise (r d : Term) := (B ▹ r) ◆ (L ▹ ((L ▹ d) ◆ B)) ◆ B
def power (r d e : Term) := fold (eval e) (K ▹ raise r d)

theorem raise_at (r d : Term) (w f : Completion) :
    value (raise r d) •ₐ w •ₐ f =
      value r •ₐ (value B •ₐ w •ₐ (value C •ₐ value B •ₐ value d •ₐ (value B •ₐ f))) := by
  simp only [raise,value_comp,value_app,comp_apply,vc,vb]

theorem raised {X Z : Set Completion} {r : Term} {w : Completion} (d : Term)
    (h : Observes X (value r)) (j : Observes Z w) :
    Observes {z | ∃ a ∈ X, ∃ t ∈ Z, z = value d •ₐ a •ₐ t} (value (raise r d) •ₐ w) := by
  intro f g
  simp only [raise_at,h _ _,vb,vc,j _ _]
  constructor
  · rintro k _ ⟨a,i,t,l,rfl⟩
    exact k a i t l
  intro k a i t l
  exact k _ ⟨a,i,t,l,rfl⟩

theorem uniform {X : Set Completion} {r : Term} (h : Observes X (value r))
    (d e : Term) (n : ℕ) :
    Observes (after X (value d) (value e) n) (value (power r d e) •ₐ size n) := by
  induction n with
  | zero =>
    rw [size_zero,power,empty,after]
    intro f g
    simp only [eval_at,Set.forall_mem_singleton]
  | succ n ih =>
    rw [size_succ,power,full,value_app,vk,after]
    exact raised d h ih

end Hstar.Observation.Completion.ScottData
