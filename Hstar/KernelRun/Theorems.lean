module

public import Hstar.KernelRun.Erase
public import Hstar.KernelRun.Uniform
import Hstar.KernelRun.Index

/-! # One uniform archive for theorems and for supplied proofs -/

@[expose] public section
namespace Hstar.KernelRun


open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open KernelQuote
open Observation (Completion)
open Observation.Completion (embed app_embed)
open ExprQuotient (denote app_iSup_left matchTerm)
local infixl:70 " ◆ " => Observation.Completion.app

namespace Archive

variable (env : Lean.Kernel.Environment) (fuel depth : USize)

def passed (t : QuotedTree) := Wire.driver env fuel depth (Wire.bits t) = true

/-- Meaning exists even before an implementation of the external checker is supplied. -/
def proofs : Completion := row (passed env fuel depth)

theorem pair (g : Lean.ConstantVal) (w : QuotedTree) :
    denote (.node (header.put g) w) ≤ proofs env fuel depth ↔
    ∃ p, expr.put p = w ∧ Accepted env fuel depth g p :=
  (member _ _).trans (Wire.tree_iff ..)

theorem header_iff (g : Lean.ConstantVal) :
    statements (passed env fuel depth) (header.put g) ↔
    ∃ p, Accepted env fuel depth g p := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨p,_,k⟩ := (Wire.tree_iff env fuel depth g w).mp h
    exact ⟨p,k⟩
  rintro ⟨p,h⟩
  exact ⟨expr.put p,(Wire.tree_iff ..).mpr ⟨p,rfl,h⟩⟩

theorem theorem_iff (g : Lean.ConstantVal) :
    denote (header.put g) ≤ erase (proofs env fuel depth) ↔
    ∃ p, Accepted env fuel depth g p := by
  rw [proofs,erase_row,member,header_iff]

theorem finite (h : Executable (Wire.driver env fuel depth)) :
    ∃ x : Term, embed (val x) = proofs env fuel depth := by
  obtain ⟨_,d,k⟩ := h
  exact ⟨library d,(library_exact d).trans ((same _ _).mpr k)⟩

/-- One closed program answers all queries in every sound extension of the nine rules. -/
theorem uniform_archive (h : Executable (Wire.driver env fuel depth)) :
    ∃ x : Term, embed (val x) = proofs env fuel depth ∧
      ∀ {s : Bundle}, Head.rules ⊆ s → Certified s → ∀ g : Lean.ConstantVal,
        (Proves s (.nle (matchTerm (header.put g) ▹ forget x) BOT) ↔
          ∃ p, Accepted env fuel depth g p) ∧
        ∀ w, Proves s (.nle (matchTerm w ▹ advance (header.put g) x) BOT) ↔
          ∃ p, expr.put p = w ∧ Accepted env fuel depth g p := by
  obtain ⟨x,e⟩ := finite env fuel depth h
  refine ⟨x,e,fun i j g => ⟨?_,fun w => ?_⟩⟩
  · exact (extract i j e (header.put g)).trans (header_iff ..)
  exact (recover i j e _ w).trans (Wire.tree_iff ..)

end Archive

end Hstar.KernelRun
