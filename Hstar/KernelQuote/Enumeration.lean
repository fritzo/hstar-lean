module

public import Hstar.KernelQuote.Generator
import Hstar.Oracle.Coupled
import Mathlib.Order.CompleteLattice.Basic
public import Hstar.ObservationCompletion

/-! # Scott enumeration is exact even for nonlinear observers -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation (Completion)
open Observation.Completion (embed embed_sup embed_bot_le app_embed embed_fixed iSup_app_embed
  embedding)

namespace Generate

theorem grow_le (r f : Behavior) (z : Completion) :
    embed (val grow ◇ r ◇ f) ≤ z ↔
    embed (f ◇ quoteTree .leaf) ≤ z ∧ embed (r ◇ (val cross ◇ r ◇ f)) ≤ z := by
  rw [grow_apply,embed_sup,sup_le_iff]

theorem all_le (f : Behavior) (z : Completion) :
    embed (val allTrees ◇ f) ≤ z ↔ ∀ t, embed (f ◇ quoteTree t) ≤ z := by
  rw [denote_all]
  constructor
  · intro h t
    induction t generalizing f with
    | leaf => rw [fixed_unfold,grow_le] at h; exact h.1
    | node a b ha hb =>
      rw [fixed_unfold,grow_le] at h
      have hl := ha _ h.2
      rw [cross_apply] at hl
      simpa only [send_apply,quoteTree_node] using hb _ hl
  · intro h
    rw [← app_embed,embed_fixed,iSup_app_embed]
    apply iSup_le
    intro n
    rw [app_embed]
    induction n generalizing f with
    | zero => rw [unfold,bot_apply]; exact embed_bot_le _
    | succ n ih =>
      rw [unfold,grow_le]
      refine ⟨h .leaf, ih _ fun a => ?_⟩
      rw [cross_apply]
      apply ih
      intro b
      rw [send_apply]
      exact h (.node a b)

theorem live (f : Behavior) :
    val allTrees ◇ f ≠ ⊥ ↔ ∃ t, f ◇ quoteTree t ≠ ⊥ := by
  have eq (a : Behavior) : embed a ≤ embed ⊥ ↔ a = ⊥ :=
    ⟨fun h => embedding.injective (le_antisymm h (embed_bot_le _)),fun h => h ▸ le_rfl⟩
  have h := all_le f (embed ⊥)
  simp only [eq] at h
  exact (not_congr h).trans not_forall

end Generate

end Hstar.KernelQuote
