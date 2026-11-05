module

public import Hstar.QuotedTree
public import Hstar.ObservationCompletion
public import Hstar.ContinuationPairs

/-!
# A finite SKJ enumerator for every finite quoted binary tree

Enumeration is by callbacks. Each callback receives one complete quote;
joins occur outside quoted values. Finite fixed-point stages are finite
lists, giving exactness against arbitrary completed upper bounds.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar

local notation "v0" => Expr.var none
local notation "v1" => Expr.var (some none)
local notation "v2" => Expr.var (some (some none))

namespace Term

def quotedRight : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app v2 (.app (.app (.const .quotedNode) v1) v0)))))

def quotedLeft : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app v2 (.app (.app (.const .quotedRight) v1) v0)))))

def quotedCombine : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app v2 (.app (.app (.const .quotedLeft) v1) v0)))))

def quotedTreeStep : Term := Expr.close (Expr.abstract
  (.app (.app (.const .j) v0)
    (.app (.app (.const .j) (.const (.app .continuation .k)))
      (.app (.app (.const .quotedCombine) v0) v0))))

def quotedTrees : Term := .app .leastFixedPoint .quotedTreeStep

end Term

namespace Observation.Behavior

local infixl:70 " ⬝ " => Observation.Behavior.app

def quotedReturn (t : QuotedTree) : Behavior := app continuation (quoteTree t)

def quotedFold : List QuotedTree → Behavior
  | [] => ⊥
  | t :: ts => quotedReturn t ⊔ quotedFold ts

def quotedNext (ts : List QuotedTree) : List QuotedTree :=
  ts ++ (.leaf :: ts.flatMap (fun a => ts.map (QuotedTree.node a)))

def quotedStages : Nat → List QuotedTree
  | 0 => []
  | n + 1 => quotedNext (quotedStages n)

def quotedTrees : Behavior := fixed (Algebra.denote .quotedTreeStep)

theorem quotedReturn_apply (t : QuotedTree) (f : Behavior) :
    quotedReturn t ⬝ f = f ⬝ quoteTree t := continuation_apply _ _

theorem quotedRight_apply (f a b : Behavior) :
    Algebra.denote Term.quotedRight ⬝ f ⬝ a ⬝ b = f ⬝ quotedNode a b := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote Term.quotedRight) f) a) b = _
  simp only [Term.quotedRight, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend]
  rfl


theorem quotedLeft_apply (s f a : Behavior) :
    Algebra.denote Term.quotedLeft ⬝ s ⬝ f ⬝ a =
      s ⬝ (Algebra.denote Term.quotedRight ⬝ f ⬝ a) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote Term.quotedLeft) s) f) a = _
  simp only [Term.quotedLeft, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend]
  rfl


theorem quotedCombine_apply (r s f : Behavior) :
    Algebra.denote Term.quotedCombine ⬝ r ⬝ s ⬝ f =
      r ⬝ (Algebra.denote Term.quotedLeft ⬝ s ⬝ f) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote Term.quotedCombine) r) s) f = _
  simp only [Term.quotedCombine, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend]
  rfl


theorem quotedFold_append (xs ys : List QuotedTree) :
    quotedFold (xs ++ ys) = quotedFold xs ⊔ quotedFold ys := by
  induction xs with
  | nil => exact (bot_sup_eq _).symm
  | cons x xs ih => rw [List.cons_append, quotedFold, ih, quotedFold, sup_assoc]

theorem quotedFold_right (ts : List QuotedTree) (a : QuotedTree) (f : Behavior) :
    quotedFold ts ⬝ (Algebra.denote Term.quotedRight ⬝ f ⬝ quoteTree a) =
      quotedFold (ts.map (QuotedTree.node a)) ⬝ f := by
  induction ts with
  | nil => simp only [quotedFold, List.map_nil, bot_apply]
  | cons t ts ih =>
    rw [quotedFold, sup_app, quotedReturn_apply, quotedRight_apply, ih,
      List.map_cons, quotedFold, sup_app, quotedReturn_apply, quoteTree_node]

theorem quotedFold_combine (xs ys : List QuotedTree) :
    Algebra.denote Term.quotedCombine ⬝ quotedFold xs ⬝ quotedFold ys =
      quotedFold (xs.flatMap (fun a => ys.map (QuotedTree.node a))) := by
  apply ext
  intro f
  rw [quotedCombine_apply]
  induction xs with
  | nil => simp only [quotedFold, bot_apply, List.flatMap_nil]
  | cons x xs ih =>
    rw [quotedFold, sup_app, quotedReturn_apply, quotedLeft_apply, quotedFold_right, ih,
      List.flatMap_cons, quotedFold_append, sup_app]

theorem quotedTreeStep_apply (r : Behavior) :
    Algebra.denote Term.quotedTreeStep ⬝ r =
      r ⊔ (quotedReturn .leaf ⊔ (Algebra.denote Term.quotedCombine ⬝ r ⬝ r)) := by
  change Algebra.app (Algebra.denote Term.quotedTreeStep) r = _
  simp only [Term.quotedTreeStep, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, Algebra.j_apply]
  rfl

theorem unfold_quotedTreeStep (n : Nat) :
    unfold (Algebra.denote .quotedTreeStep) n = quotedFold (quotedStages n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unfold, ih, quotedTreeStep_apply, quotedFold_combine, quotedStages,
      quotedNext, quotedFold_append, quotedFold]

theorem quotedTrees_closed : quotedReturn .leaf ≤ quotedTrees ∧
    Algebra.denote Term.quotedCombine ⬝ quotedTrees ⬝ quotedTrees ≤ quotedTrees := by
  have hh : quotedTrees ⊔ (quotedReturn .leaf ⊔
      (Algebra.denote Term.quotedCombine ⬝ quotedTrees ⬝ quotedTrees)) ≤ quotedTrees := by
    rw [← quotedTreeStep_apply]
    exact (fixed_unfold _).symm.le
  exact (sup_le_iff.mp (sup_le_iff.mp hh).2)

theorem quotedReturn_le_quotedTrees (t : QuotedTree) : quotedReturn t ≤ quotedTrees := by
  induction t with
  | leaf => exact quotedTrees_closed.1
  | node a b ha hb =>
    have hc := (app_mono (app_mono (le_rfl : (Algebra.denote Term.quotedCombine : Behavior) ≤ _) ha) hb).trans
      quotedTrees_closed.2
    have he : Algebra.denote Term.quotedCombine ⬝ quotedReturn a ⬝ quotedReturn b =
        quotedReturn (.node a b) := by
      apply ext
      intro f
      rw [quotedCombine_apply, quotedReturn_apply, quotedLeft_apply, quotedReturn_apply,
        quotedRight_apply, quotedReturn_apply, quoteTree_node]
    rwa [he] at hc

theorem denote_quotedTrees : (Algebra.denote Term.quotedTrees : Behavior) = quotedTrees := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote .quotedTreeStep) = _
  exact leastFixedPoint_apply _

end Observation.Behavior

namespace Observation.Completion

open Behavior

theorem embed_quotedFold_le_iff (ts : List QuotedTree) (z : Completion) :
    embed (quotedFold ts) ≤ z ↔ ∀ t ∈ ts, embed (quotedReturn t) ≤ z := by
  induction ts with
  | nil => simp only [quotedFold, embed_bot_le, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons t ts ih =>
    simp only [quotedFold, embed_sup_le_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem embed_quotedTrees_le_iff (z : Completion) :
    embed quotedTrees ≤ z ↔ ∀ t : QuotedTree, embed (quotedReturn t) ≤ z := by
  constructor
  · intro h t
    exact ((embed_le_iff _ _).mpr (quotedReturn_le_quotedTrees t)).trans h
  · intro h
    rw [quotedTrees, embed_fixed_le_iff]
    intro n
    rw [unfold_quotedTreeStep]
    exact (embed_quotedFold_le_iff _ _).mpr (fun t _ => h t)

theorem embed_quotedTrees : embed quotedTrees = sSup {c | ∃ t : QuotedTree, c = embed (quotedReturn t)} := by
  apply le_antisymm
  · exact (embed_quotedTrees_le_iff _).mpr (fun t => le_sSup ⟨t, rfl⟩)
  · apply sSup_le
    rintro _ ⟨t, rfl⟩
    exact (embed_le_iff _ _).mpr (quotedReturn_le_quotedTrees t)

end Observation.Completion

namespace Observation.Behavior

theorem quotedTrees_trace_iff (args : List Code) :
    args ∈ quotedTrees.traces ↔ ∃ t : QuotedTree, args ∈ (quotedReturn t).traces := by
  constructor
  · intro h
    change args ∈ (Completion.embed quotedTrees).carrier at h
    rw [Completion.embed_quotedTrees] at h
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact (traces_le_iff _ _).mpr (quotedReturn_le_quotedTrees t) ht

private theorem quoted_app_trace (f : Behavior) (x : Code) (args : List Code) :
    args ∈ (app f (ofCode x)).traces ↔ x :: args ∈ f.traces := by
  induction f using Quotient.inductionOn with | h f
  change Probe (.app f x) args ↔ Probe f (x :: args)
  exact probe_app f x args

/-- Every callback observation uses one coherent finite quoted tree. -/
theorem quotedTrees_callback_trace_iff (f : Behavior) (args : List Code) :
    args ∈ (app quotedTrees f).traces ↔
      ∃ t : QuotedTree, args ∈ (app f (quoteTree t)).traces := by
  induction f using Quotient.inductionOn with | h f
  change args ∈ (app quotedTrees (ofCode f)).traces ↔
    ∃ t : QuotedTree, args ∈ (app (ofCode f) (quoteTree t)).traces
  rw [quoted_app_trace, quotedTrees_trace_iff]
  apply exists_congr
  intro t
  rw [← quoted_app_trace, quotedReturn_apply]

end Observation.Behavior

namespace Observation.Completion

/-- A finite SKJ callback enumerator realizes the exact completed supremum
of its outputs on all finite quoted inputs. -/
theorem embed_quotedTrees_callback (f : Behavior) :
    embed (Behavior.app Behavior.quotedTrees f) =
      sSup {c | ∃ t : QuotedTree, c = embed (Behavior.app f (Behavior.quoteTree t))} := by
  apply le_antisymm
  · intro args h
    obtain ⟨t, ht⟩ := (Behavior.quotedTrees_callback_trace_iff f args).mp h
    exact ⟨embed _, ⟨t, rfl⟩, ht⟩
  · rintro args ⟨_, ⟨t, rfl⟩, ht⟩
    exact (Behavior.quotedTrees_callback_trace_iff f args).mpr ⟨t, ht⟩

end Observation.Completion
end Hstar
