module

public import Hstar.Oracle.ScottPresentation
public import Hstar.Oracle.BitStreams
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteRange

/-! # Booleans use a cast and a totality test, with both outcomes directly observed -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "R" => (Term.app Term.k Term.identity)

open Reflection.Merge (pair_at)
open Reflection.Formal (push)
open Cut.OpenModel (pair_eq)
open StreamOrder (bit bit_at)

def bits := Set.range bit
def decides := eval I ◆ eval I
def branches := push (eval K) (eval R)

theorem select (x : Completion) :
    x ∈ bits ↔ value Term.boolCast •ₐ x = x ∧ value decides •ₐ x = value I := by
  have e : value Term.boolCast = embed Behavior.boolCast := rfl
  rw [e,bool_fixed_iff,decides,value_comp,comp_apply,eval_at,eval_at]
  constructor
  · rintro ⟨b,rfl⟩
    rw [bit_at,ite_self]
    cases b
    · exact ⟨⟨_,rfl,Or.inr (Or.inr (Or.inl rfl))⟩,rfl⟩
    exact ⟨⟨_,rfl,Or.inr (Or.inl rfl)⟩,rfl⟩
  rintro ⟨⟨x,rfl,m⟩,k⟩
  rcases m with rfl|rfl|rfl|rfl
  · rw [bot_apply,bot_apply] at k
    exact (Plotkin.idB_ne_bot (embedding.injective k.symm)).elim
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩
  rw [top_apply,top_apply] at k
  exact (TestingLogic.Verdict.identity_ne_top (embedding.injective k.symm)).elim

theorem branches_at : TraceTest.Observes bits (value branches) := by
  intro f g
  simp only [branches,pair_at,TraceTest.pair_le,eval_at,bits,Set.forall_mem_range]
  constructor
  · rintro ⟨a,b⟩ i
    cases i
    · exact b
    exact a
  intro h
  exact ⟨h true,h false⟩

def boolean : Presentation bits where
  left := push Term.boolCast decides
  right := push I (K ▹ I)
  observer := branches
  guard := by
    ext x
    change x ∈ bits ↔ value (push Term.boolCast decides) •ₐ x = value (push I (K ▹ I)) •ₐ x
    rw [pair_at,pair_at,pair_eq,vi,value_app,vk,select]
  observes := branches_at

end Hstar.Observation.Completion.ScottData
