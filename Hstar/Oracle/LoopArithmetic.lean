module

public import Hstar.Oracle.LoopGround
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.LoopDecoder

/-! # Thirteen unary clauses and six closed equations for second-order arithmetic
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
namespace Ground
open Hstar.Algebra
open Reflection.Finite (Alphabet)
open Power (Ctx Env)
open DataTerms (value)
open Audit (act compose open_base)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

def scott : Alphabet := {z := .k, s := .inr, k := .identity}

theorem scott_valid : scott.OrbitValid := by
  refine ⟨Shallow.OrbitSplit.iff_points.mpr ⟨?_,?_⟩,fun d => False.elim d⟩
  · exact identity_apply _
  intro i
  exact identity_apply _

theorem scott_domain : Represents scott .j := by
  have h := unboxed scott_valid
  intro P
  obtain ⟨p,rfl⟩ := h P
  refine ⟨p,funext fun i => ?_⟩
  simp only [extent,DataTerms.value_comp,comp_apply,
    show value scott.k = embed (Algebra.denote Term.identity) from rfl,identity_apply]

theorem pure {a : Alphabet} (z : v(a.k ▹ a.z) = v(.k)) (s : v(a.k ◆ a.s) = v(.inr)) :
    Decoder a [] where
  head := .of_open z
  tail := .ap (.refl _) (.of_open s)
  valid _ _ d := False.elim (List.not_mem_nil d)

theorem scott_decoder : Decoder scott [] := by
  apply pure
  · exact Algebra.identity_apply _
  apply open_base.ext
  intro x
  rw [compose]
  exact Algebra.identity_apply _

def standard := theory scott .j []

theorem length : standard.equalities.length = 8 ∧ standard.clauses.length = 13 :=
  ⟨rfl,rfl⟩

variable {Γ : Ctx}

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := standard.Derives () (target scott .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source scott_valid scott_decoder scott_domain p

theorem orbit {a : Alphabet} (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let op := Term.j ◆ a.k
    let goal := (theory a op (localPairs a)).Derives () (target a op p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source h (decoded h) (unboxed h) p

theorem singletons (p : Power.Source.Formula Γ) :
    let a := MaskStream.alphabet
    let goal := (theory a .j (localPairs a)).Derives () (target a .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source MaskStream.valid (decoded MaskStream.valid) direct p

end Ground

end Loop

end Hstar.Observation.Completion.Reflection
