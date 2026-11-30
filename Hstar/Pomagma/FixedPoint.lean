module

public import Hstar.LeastFixedPoint
import Hstar.Pomagma.Combinators

/-!
# Operational leastness of Pomagma's Turing combinator

The source term uses the worker `B (S I) (W I)`. Exposing a recursive
call from a bounded successful observation uses up head steps.
-/

@[expose] public section

namespace Hstar.Observation

private def turingWorkerCode : Code := .app (.app .compose (.app .s .ident)) .selfApply

private def turingCall (f : Code) : Code := .app (.app .selfApply turingWorkerCode) f

private theorem turing_contract {n : Nat} {f : Code} {args : List Code}
    (h : Within n (turingCall f) args) :
    ∃ m, m < n ∧ Within m (.app f (turingCall f)) args := by
  cases h with | app h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | w h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | i h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | b h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | s h =>
  cases h with | app h =>
  cases h with | app h =>
  cases h with | i h =>
  exact ⟨_, by omega, .app h⟩

namespace Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "W" => (Algebra.denote Term.w : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "worker" => Algebra.comp (app S I) (app W I)

theorem leastFixedPoint_eq_turing : Y = app worker worker := by
  have hworker (x f : Behavior) : app (app worker x) f = app f (app (app x x) f) := by
    simp only [comp_apply, subs_apply, copy_apply, identity_apply]
  have hcode : ofCode turingWorkerCode = worker := by
    change app (app (ofCode .compose) (app (ofCode .s) (ofCode .ident)))
      (ofCode .selfApply) = _
    rw [primitive_b_eq, primitive_i_eq, selfApply_eq]
    rfl
  apply ext
  intro f
  rw [leastFixedPoint_apply]
  apply le_antisymm
  · exact fixed_le (hworker worker f).ge
  · induction f using Quotient.inductionOn with | h f
    change app (app worker worker) (ofCode f) ≤ fixed (ofCode f)
    rw [fixed_ofCode, ← hcode]
    have hcall : ofCode (turingCall f) = app (app (ofCode turingWorkerCode)
        (ofCode turingWorkerCode)) (ofCode f) := by
      change app (app (ofCode .selfApply) (ofCode turingWorkerCode)) (ofCode f) = _
      rw [selfApply_eq]
      change app (app (app W I) (ofCode turingWorkerCode)) (ofCode f) = _
      rw [copy_apply, identity_apply]
    rw [← hcall]
    exact guarded_le_prefixed turing_contract
      (equiv_of_head (fun args => (fixed_unfold_head f args).symm)).1

end Behavior
end Hstar.Observation
