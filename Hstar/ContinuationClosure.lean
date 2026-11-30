module

public import Hstar.ContinuationPairs
public import Hstar.Head.Exposure
import Hstar.AdjointPairs
import Hstar.Pair.Approximation

/-!
# Joining continuation retractions while keeping their section fixed

The old notes' n-ary continuation retractions have the same section.
A finite closure term combines all of them into one admissible pair, so
one observation can use different arities at different occurrences.
No greatest-partner or completeness assertion is made.
-/

@[expose] public section

namespace Hstar

namespace Term

/-- λr q x. r (q ∘ CB (C I x)). -/
def continuationNext : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.var (some (some none)))
    (.app (.app (.const .b) (.var (some none)))
      (.app (.const .cb) (.app (.const .continuation) (.var none))))))))

def continuationAll : Term :=
  .app (.app .closure .continuationNext) (.evalAt .identity)

def continuationArity : Nat → Term
  | 0 => .evalAt .identity
  | n + 1 => .app .continuationNext (continuationArity n)

end Term

namespace Observation.Behavior

open scoped Algebra

/-- Retraction closure is sound whenever a step preserves the fixed section. -/
theorem closure_admissible_retraction (a r t : Behavior)
    (hr : Algebra.Admissible r t)
    (ha : ∀ q, Algebra.Admissible q t → Algebra.Admissible (app a q) t) :
    Algebra.Admissible (app (closure a) r) t := by
  have hi : ∀ n, Algebra.Admissible (unfold (closureBody a r) n) t := by
    intro n
    induction n with
    | zero =>
      apply (Algebra.admissible_iff _ _).mpr
      intro x
      change app ⊥ (app t x) ≤ x
      rw [bot_apply]
      exact _root_.bot_le
    | succ n ih =>
      rw [unfold, closureBody_apply, Algebra.admissible_sup_left]
      exact ⟨hr, ha _ ih⟩
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app (app (closure a) r) (app t x) ≤ x
  rw [closure_apply]
  apply (fixed_app_le_iff_unfold _ _ _).mpr
  intro n
  exact (Algebra.admissible_iff _ _).mp (hi n) x

def continuationNext : Behavior := Algebra.denote .continuationNext
def continuationAll : Behavior := app (closure continuationNext) (evalAt (Algebra.denote .identity))

def continuationArity : Nat → Behavior
  | 0 => evalAt (Algebra.denote .identity)
  | n + 1 => app continuationNext (continuationArity n)

def continuationTuple : List Behavior → Behavior
  | [] => Algebra.denote .identity
  | x :: xs => Algebra.comp (continuationTuple xs) (evalAt x)

theorem continuationNext_apply (r q x : Behavior) :
    app (app (app continuationNext r) q) x =
      app r (Algebra.comp q (app (Algebra.denote .cb) (evalAt x))) := by
  change Algebra.denote .continuationNext ⬝ r ⬝ q ⬝ x = _
  simp only [Term.continuationNext, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem continuation_pre_eval (f x : Behavior) :
    Algebra.comp (app continuation f) (app (Algebra.denote .cb) (evalAt x)) =
      app continuation (app f x) := by
  apply ext
  intro k
  rw [comp_apply, continuation_apply]
  change Algebra.denote .cb ⬝ evalAt x ⬝ k ⬝ f = _
  rw [Algebra.cb_apply]
  change app k (app (evalAt x) f) = _
  rw [evalAt_apply, continuation_apply]

theorem continuationNext_continuation (r f x : Behavior) :
    app (app (app continuationNext r) (app continuation f)) x =
      app r (app continuation (app f x)) := by
  rw [continuationNext_apply, continuation_pre_eval]

theorem continuationNext_admissible {r : Behavior} (h : Algebra.Admissible r continuation) :
    Algebra.Admissible (app continuationNext r) continuation := by
  apply (Algebra.admissible_iff _ _).mpr
  intro f
  apply Algebra.le_of_app_le
  intro x
  change app (app (app continuationNext r) (app continuation f)) x ≤ app f x
  rw [continuationNext_continuation]
  exact (Algebra.admissible_iff _ _).mp h (app f x)

theorem continuationNext_exact {r : Behavior}
    (h : Algebra.comp r continuation = Algebra.denote .identity) :
    Algebra.comp (app continuationNext r) continuation = Algebra.denote .identity := by
  apply ext
  intro f
  apply ext
  intro x
  rw [comp_apply]
  rw [continuationNext_continuation, identity_apply]
  have he := congrArg (fun g : Behavior => app g (app f x)) h
  rw [comp_apply, identity_apply] at he
  exact he

theorem continuationArity_exact (n : Nat) :
    Algebra.comp (continuationArity n) continuation = Algebra.denote .identity := by
  induction n with
  | zero => exact continuation_pair_exact
  | succ n ih => exact continuationNext_exact ih

theorem continuationAll_admissible : Algebra.Admissible continuationAll continuation :=
  closure_admissible_retraction continuationNext (evalAt (Algebra.denote .identity)) continuation
    continuation_pair_exact.le (fun _ h => continuationNext_admissible h)

theorem continuationArity_le_all (n : Nat) : continuationArity n ≤ continuationAll := by
  induction n with
  | zero => exact le_closure _ _
  | succ n ih => exact (app_mono le_rfl ih).trans (map_closure_le _ _)

theorem continuationAll_exact : Algebra.comp continuationAll continuation = Algebra.denote .identity := by
  apply continuationAll_admissible.antisymm
  have h := Algebra.comp_mono (continuationArity_le_all 0) (le_rfl : continuation ≤ continuation)
  change Algebra.comp (evalAt (Algebra.denote .identity)) continuation ≤ _ at h
  rw [continuation_pair_exact] at h
  exact h

/-- The arity-n retraction passes the Church tuple of its n actual arguments. -/
theorem continuationArity_apply (xs : List Behavior) (q : Behavior) :
    applyList (app (continuationArity xs.length) q) xs = app q (continuationTuple xs) := by
  induction xs generalizing q with
  | nil => exact evalAt_apply _ _
  | cons x xs ih =>
    change applyList (app (app (app continuationNext (continuationArity xs.length)) q) x) xs = _
    rw [continuationNext_apply, ih, comp_apply]
    have he : app (app (Algebra.denote .cb) (evalAt x)) (continuationTuple xs) =
        Algebra.comp (continuationTuple xs) (evalAt x) := by
      apply ext
      intro y
      rw [comp_apply]
      exact Algebra.cb_apply (D := Behavior) (evalAt x) (continuationTuple xs) y
    rw [he]
    rfl

theorem continuationTuple_apply (xs : List Behavior) (f : Behavior) :
    app (continuationTuple xs) f = applyList f xs := by
  induction xs generalizing f with
  | nil => exact identity_apply f
  | cons x xs ih =>
    rw [continuationTuple, comp_apply, evalAt_apply, ih]
    rfl

theorem continuationArity_one_apply (q x : Behavior) :
    app (app (continuationArity 1) q) x = app q (app continuation x) := by
  have h := continuationArity_apply [x] q
  simpa only [List.length_cons, List.length_nil, applyList, continuationTuple,
    Algebra.identity_comp, evalAt] using h

theorem continuationArity_zero_self :
    app (continuationArity 0) (continuationArity 0) = Algebra.denote .identity := by
  change app (evalAt (Algebra.denote .identity)) (evalAt (Algebra.denote .identity)) = _
  rw [evalAt_apply, evalAt_apply, identity_apply]

theorem continuationArity_one_self :
    app (continuationArity 1) (continuationArity 1) = Algebra.denote .identity := by
  apply ext
  intro x
  rw [continuationArity_one_apply, identity_apply]
  have h := congrArg (fun r : Behavior => app r x) (continuationArity_exact 1)
  rw [comp_apply, identity_apply] at h
  exact h

theorem continuationArity_zero_one :
    app (continuationArity 0) (continuationArity 1) = continuation := by
  apply ext
  intro x
  change app (app (evalAt (Algebra.denote .identity)) (continuationArity 1)) x = _
  rw [evalAt_apply, continuationArity_one_apply, identity_apply]

/-- One mixed-arity observation succeeds on the joined retraction but on neither part. -/
theorem continuationArity_join_observation :
    applyList (app (continuationArity 0) (continuationArity 0)) [⊥, ⊤] = ⊥ ∧
    applyList (app (continuationArity 1) (continuationArity 1)) [⊥, ⊤] = ⊥ ∧
    applyList
      (app (continuationArity 0 ⊔ continuationArity 1) (continuationArity 0 ⊔ continuationArity 1))
      [⊥, ⊤] = ⊤ := by
  have cross : continuation ≤
      app (continuationArity 0 ⊔ continuationArity 1) (continuationArity 0 ⊔ continuationArity 1) := by
    rw [← continuationArity_zero_one]
    exact app_mono le_sup_left le_sup_right
  have hc := applyList_mono cross [⊥, ⊤]
  simp only [applyList, continuation_apply, top_apply] at hc
  refine ⟨?_, ?_, _root_.le_top.antisymm hc⟩
  · rw [continuationArity_zero_self]
    simp only [applyList, identity_apply, bot_apply]
  · rw [continuationArity_one_self]
    simp only [applyList, identity_apply, bot_apply]

theorem continuationArity_pair_le_all (n : Nat) :
    Algebra.pair (continuationArity n) continuation ≤ Algebra.pair continuationAll continuation :=
  pair_mono (continuationArity_le_all n) le_rfl

theorem denote_continuationAll : (Algebra.denote .continuationAll : Behavior) = continuationAll := by
  rfl

theorem denote_continuationArity (n : Nat) :
    (Algebra.denote (Term.continuationArity n) : Behavior) = continuationArity n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (app continuationNext) ih

end Observation.Behavior
end Hstar
