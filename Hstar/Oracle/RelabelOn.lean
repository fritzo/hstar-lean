module

public import Hstar.Oracle.RelabelPoint
public import Hstar.Oracle.OrbitObservers
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Restricted relabeling squares characterize substitutions on observable domains -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
open DataTerms (value value_app)

open TraceTest (Observes pre)
variable {X : Set Completion} {r u : Completion}

def squareOn (r u p : Completion) :=
  r ○ (u ○ (B •ₐ p)) = r ○ ((B •ₐ p) ○ u)

def NaturalOn (r u : Completion) :=
  squareOn r u (value push) ∧ squareOn r u (value dispatch)

theorem squareOn_iff (h : Observes X r) (p : Completion) :
    squareOn r u p ↔ ∀ x ∈ X, Respects (C •ₐ u •ₐ x) p := by
  have ax (a b : Completion) : a = b ↔ ∀ z, a •ₐ z = b •ₐ z :=
    ⟨fun e z => by rw [e],ext_app⟩
  rw [squareOn,ax]
  simp only [comp_apply,h.eq,Respects,tran_apply,TraceTest.blue]
  exact ⟨fun i x k f => i f x k,fun i f x k => i x k f⟩

theorem character (h : Observes X r) :
    NaturalOn r u ↔ ∀ x ∈ X, ∀ f, u •ₐ f •ₐ x = f •ₐ (u •ₐ I •ₐ x) := by
  rw [NaturalOn,squareOn_iff h,squareOn_iff h]
  simp only [← forall_and,consumer,tran_apply]

theorem native (h : Observes X r) :
    NaturalOn r u ↔ r ○ u = r ○ (C •ₐ B •ₐ (u •ₐ I)) := by
  rw [character h]
  constructor
  · intro k
    apply ext_app
    intro f
    rw [comp_apply,comp_apply,pre,h.eq]
    exact fun x i => by rw [k x i,comp_apply]
  intro k x i f
  have j := congrArg (fun t => t •ₐ f) k
  simp only [comp_apply,pre,h.eq] at j
  exact j x i

theorem reindex_on (h : Observes X r) (p : Completion) : NaturalOn r (C •ₐ B •ₐ p) := by
  apply (character h).mpr
  intro x _ f
  rw [pre,comp_apply,pre,comp_apply,identity_apply]

end Hstar.Observation.Completion.Relabel
