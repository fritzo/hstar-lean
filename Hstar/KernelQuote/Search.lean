module

public import Hstar.KernelQuote.Convergence
import Hstar.Oracle.Coupled

/-! # Existential search by enumerating one whole witness at a time -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation (Completion)
open Observation.Completion (embed embed_sup embed_bot_le app_embed embed_fixed iSup_app_embed embedding)
open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

/-! ## A finite enumerator that keeps each candidate intact -/

namespace Generate

def send : Term := Expr.closeFin
  (v2 ⋆ (.const .quotedNode ⋆ v1 ⋆ v0)).bindFin.bindFin.bindFin

def cross : Term := Expr.closeFin
  (v2 ⋆ (.const send ⋆ v1 ⋆ v0)).bindFin.bindFin.bindFin

def grow : Term := Expr.closeFin
  (.const .j ⋆ (v0 ⋆ .const .k) ⋆ (v1 ⋆ (.const cross ⋆ v1 ⋆ v0))).bindFin.bindFin

def allTrees : Term := .leastFixedPoint ▹ grow

theorem send_apply (f a b : Behavior) :
    val send ◇ f ◇ a ◇ b = f ◇ quotedNode a b := by
  simp only [send, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem cross_apply (r f a : Behavior) :
    val cross ◇ r ◇ f ◇ a = r ◇ (val send ◇ f ◇ a) := by
  simp only [cross, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem grow_apply (r f : Behavior) :
    val grow ◇ r ◇ f = (f ◇ quoteTree .leaf) ⊔ (r ◇ (val cross ◇ r ◇ f)) := by
  rw [← j_apply]
  simp only [grow, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem denote_all : val allTrees = fixed (val grow) := leastFixedPoint_apply (val grow)

end Generate

/-! ## Scott enumeration is exact even for nonlinear observers -/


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

/-! ## Existential proof search over all syntax by one Horn judgment -/

/-- All dependence on the witness stays underneath the callback. -/
def search (check : Term) := Generate.allTrees.comp check

theorem comp_apply (f g : Term) (x : Behavior) :
    val (f.comp g) ◇ x = val f ◇ (val g ◇ x) :=
  Algebra.comp_apply (val f) (val g) x

theorem app_value (x y : Term) : val (x ▹ y) = val x ◇ val y := rfl

variable {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
include i j

theorem search_iff (check goal : Term) :
    Proves s (.nle (search check ▹ goal) BOT) ↔
      ∃ w, Proves s (.nle (check ▹ goal ▹ Term.quoteTree w) BOT) := by
  simp only [Head.exact i j,app_value,search,comp_apply,Generate.live,quoteTree]

end Hstar.KernelQuote
