module

public import Hstar.ContinuationClosure
public import Hstar.SemiJoin
import Hstar.AdjointPairs

/-!
# Continuation retractions beyond tuple arities

Arity closure alone misses even an exact linear retraction. In addition,
continuation extraction permits a nonlinear nesting rule. These results
concern the fixed section `continuation`, not completeness of A.
-/

@[expose] public section

namespace Hstar

namespace Term

/-- λq. q K BOT. -/
def continuationDiscard : Term := Expr.close (Expr.abstract
  (.app (.app (.var none) (.const .k)) (.const .bottom)))

/-- λr q. q (K (r q)). -/
def continuationNest : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.var none) (.app (.const .k)
    (.app (.var (some none)) (.var none))))))

end Term

namespace Observation.Behavior

open scoped Algebra

def continuationDiscard : Behavior := Algebra.denote .continuationDiscard
def continuationNest : Behavior := Algebra.denote .continuationNest

theorem continuationDiscard_apply (q : Behavior) :
    app continuationDiscard q = app (app q (Algebra.denote .k)) ⊥ := by
  change Algebra.denote .continuationDiscard ⬝ q = _
  simp only [Term.continuationDiscard, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, denote_bottom]
  rfl

theorem continuationDiscard_exact :
    Algebra.comp continuationDiscard continuation = Algebra.denote .identity := by
  apply ext
  intro f
  rw [comp_apply, continuationDiscard_apply, continuation_apply, k_apply, identity_apply]

theorem continuationNest_apply (r q : Behavior) :
    app (app continuationNest r) q = app q (app (Algebra.denote .k) (app r q)) := by
  change Algebra.denote .continuationNest ⬝ r ⬝ q = _
  simp only [Term.continuationNest, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem continuationNest_admissible {r : Behavior}
    (h : Algebra.Admissible r continuation) :
    Algebra.Admissible (app continuationNest r) continuation := by
  apply (Algebra.admissible_iff _ _).mpr
  intro f
  change app (app continuationNest r) (app continuation f) ≤ f
  rw [continuationNest_apply, continuation_apply, k_apply]
  exact (Algebra.admissible_iff _ _).mp h f

theorem continuationNext_bot : app continuationNext ⊥ = ⊥ := by
  apply ext
  intro q
  apply ext
  intro x
  rw [continuationNext_apply, bot_apply, bot_apply, bot_apply]

theorem continuationNext_sup (r t : Behavior) :
    app continuationNext (r ⊔ t) = app continuationNext r ⊔ app continuationNext t := by
  apply ext
  intro q
  apply ext
  intro x
  simp only [continuationNext_apply, sup_app]

/-- A finite sum of consecutive arities; the offset makes the step equation simple. -/
def continuationAritySum (offset : Nat) : Nat → Behavior
  | 0 => ⊥
  | n + 1 => continuationArity offset ⊔ continuationAritySum (offset + 1) n

theorem continuationNext_aritySum (offset n : Nat) :
    app continuationNext (continuationAritySum offset n) =
      continuationAritySum (offset + 1) n := by
  induction n generalizing offset with
  | zero => exact continuationNext_bot
  | succ n ih =>
    rw [continuationAritySum, continuationNext_sup, ih]
    rfl

theorem continuationAll_unfold (n : Nat) :
    unfold (closureBody continuationNext (continuationArity 0)) n =
      continuationAritySum 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unfold, closureBody_apply, ih, continuationNext_aritySum]
    rfl

private theorem applyList_bot (xs : List Behavior) : applyList ⊥ xs = ⊥ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change applyList (app ⊥ x) xs = ⊥
    rw [bot_apply]
    exact ih

private theorem eq_bot_of_applyList (n : Nat) (f : Behavior)
    (h : ∀ xs : List Behavior, xs.length = n → applyList f xs = ⊥) : f = ⊥ := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ext
    intro x
    rw [bot_apply]
    apply ih
    intro xs hx
    exact h (x :: xs) (by simp only [List.length_cons, hx])

theorem continuationArity_diagonal_strict (n : Nat) :
    app (app (continuationArity n) (app (Algebra.denote .w) (Algebra.denote .identity)))
      ⊥ = ⊥ := by
  let d : Behavior := app (Algebra.denote .w) (Algebra.denote .identity)
  have hd (x : Behavior) : app d x = app x x := by
    change Algebra.denote .w ⬝ Algebra.denote .identity ⬝ x = _
    rw [Algebra.w_apply, Algebra.identity_apply]
    rfl
  change app (app (continuationArity n) d) ⊥ = ⊥
  cases n with
  | zero =>
    change app (app (evalAt (Algebra.denote .identity)) d) ⊥ = ⊥
    rw [evalAt_apply, hd, identity_apply, identity_apply]
  | succ n =>
    apply eq_bot_of_applyList n
    intro xs hx
    have he := continuationArity_apply (⊥ :: xs) d
    simp only [List.length_cons, hx, applyList] at he
    rw [he, hd, continuationTuple_apply]
    change applyList (app (continuationTuple (⊥ :: xs)) ⊥) xs = ⊥
    rw [continuationTuple_apply]
    rw [applyList_bot, applyList_bot]

theorem continuationAritySum_diagonal_le_div (offset n : Nat) :
    app (continuationAritySum offset n)
      (app (Algebra.denote .w) (Algebra.denote .identity)) ≤ div := by
  induction n generalizing offset with
  | zero =>
    rw [continuationAritySum, bot_apply]
    exact _root_.bot_le
  | succ n ih =>
    rw [continuationAritySum, sup_app]
    exact sup_le ((le_div_iff_strict _).mpr (continuationArity_diagonal_strict offset)) (ih _)

/-- All tuple arities together still act strictly on self-application. -/
theorem continuationAll_diagonal_le_div :
    app continuationAll (app (Algebra.denote .w) (Algebra.denote .identity)) ≤ div := by
  rw [continuationAll, closure_apply]
  apply (fixed_app_le_iff_unfold _ _ _).mpr
  intro n
  change app (unfold (closureBody continuationNext (continuationArity 0)) n) _ ≤ div
  rw [continuationAll_unfold]
  exact continuationAritySum_diagonal_le_div 0 n

theorem continuationArity_diagonal_identity_strict (n : Nat) :
    app (app (app (continuationArity n)
      (app (Algebra.denote .w) (Algebra.denote .identity))) (Algebra.denote .identity)) ⊥ = ⊥ := by
  let d : Behavior := app (Algebra.denote .w) (Algebra.denote .identity)
  have hd (x : Behavior) : app d x = app x x := by
    change Algebra.denote .w ⬝ Algebra.denote .identity ⬝ x = _
    rw [Algebra.w_apply, Algebra.identity_apply]
    rfl
  change app (app (app (continuationArity n) d) (Algebra.denote .identity)) ⊥ = ⊥
  cases n with
  | zero =>
    change app (app (app (evalAt (Algebra.denote .identity)) d) (Algebra.denote .identity)) ⊥ = ⊥
    simp only [evalAt_apply, hd, identity_apply]
  | succ n =>
    cases n with
    | zero =>
      rw [continuationArity_one_apply, hd, continuation_apply, continuation_apply,
        identity_apply, identity_apply]
    | succ n =>
      apply eq_bot_of_applyList n
      intro xs hx
      have he := continuationArity_apply (Algebra.denote .identity :: ⊥ :: xs) d
      simp only [List.length_cons, hx, applyList] at he
      rw [he, hd, continuationTuple_apply]
      change applyList
        (app (app (continuationTuple (Algebra.denote .identity :: ⊥ :: xs))
          (Algebra.denote .identity)) ⊥) xs = ⊥
      rw [continuationTuple_apply]
      simp only [applyList, identity_apply]
      rw [applyList_bot, bot_apply, applyList_bot]

theorem continuationAritySum_diagonal_identity_le_div (offset n : Nat) :
    app (app (continuationAritySum offset n)
      (app (Algebra.denote .w) (Algebra.denote .identity))) (Algebra.denote .identity) ≤ div := by
  induction n generalizing offset with
  | zero =>
    rw [continuationAritySum, bot_apply, bot_apply]
    exact _root_.bot_le
  | succ n ih =>
    rw [continuationAritySum, sup_app, sup_app]
    exact sup_le ((le_div_iff_strict _).mpr (continuationArity_diagonal_identity_strict offset)) (ih _)

private theorem fixed_app_app_le_iff_unfold (f x y z : Behavior) :
    app (app (fixed f) x) y ≤ z ↔ ∀ n, app (app (unfold f n) x) y ≤ z := by
  constructor
  · intro h n
    exact (app_mono (app_mono (unfold_le_fixed f n) le_rfl) le_rfl).trans h
  · induction f using Quotient.inductionOn with | h f
    induction x using Quotient.inductionOn with | h x
    induction y using Quotient.inductionOn with | h y
    induction z using Quotient.inductionOn with | h z
    change (∀ n, app (app (unfold (ofCode f) n) (ofCode x)) (ofCode y) ≤ ofCode z) →
      Less (.app (.app (.fixed f) x) y) z
    intro h c hc
    let d := c.compose (.appLeft (.appLeft .hole x) y)
    have hc' : Converges (d.fill (.fixed f)) := by
      simpa only [d, Context.fill_compose, Context.fill] using hc
    obtain ⟨n, hn⟩ := (fixed_context_iff f d).mp hc'
    have hnz : Less (.app (.app (.iterate f n) x) y) z := by
      simpa only [unfold_ofCode, app_ofCode, ofCode_le] using h n
    apply hnz c
    simpa only [d, Context.fill_compose, Context.fill] using hn

/-- Applying the arity closure to self-application and I is still strict. -/
theorem continuationAll_diagonal_identity_le_div :
    app (app continuationAll (app (Algebra.denote .w) (Algebra.denote .identity)))
      (Algebra.denote .identity) ≤ div := by
  rw [continuationAll, closure_apply]
  apply (fixed_app_app_le_iff_unfold _ _ _ _).mpr
  intro n
  change app (app (unfold (closureBody continuationNext (continuationArity 0)) n) _) _ ≤ div
  rw [continuationAll_unfold]
  exact continuationAritySum_diagonal_identity_le_div 0 n

theorem continuationDiscard_diagonal :
    app continuationDiscard (app (Algebra.denote .w) (Algebra.denote .identity)) =
      Algebra.denote .k := by
  rw [continuationDiscard_apply]
  change Algebra.denote .w ⬝ Algebra.denote .identity ⬝ Algebra.denote .k ⬝ ⊥ = _
  rw [Algebra.w_apply, Algebra.identity_apply, Algebra.k_apply]

/-- An exact continuation retraction is missed by the entire tuple-arity closure. -/
theorem continuationDiscard_not_le_all : ¬ continuationDiscard ≤ continuationAll := by
  intro h
  have hd := app_mono continuationAll_diagonal_identity_le_div
    (le_rfl : (⊥ : Behavior) ≤ ⊥)
  rw [div_bot] at hd
  have hc := app_mono (app_mono (app_mono h
    (le_rfl : app (Algebra.denote .w) (Algebra.denote .identity) ≤ _))
    (le_rfl : (Algebra.denote .identity : Behavior) ≤ _)) (le_rfl : (⊥ : Behavior) ≤ ⊥)
  rw [continuationDiscard_diagonal, k_apply] at hc
  have hi : Algebra.denote .identity ≤ (⊥ : Behavior) := hc.trans hd
  have ht := app_mono hi (le_rfl : (⊤ : Behavior) ≤ ⊤)
  rw [identity_apply, bot_apply] at ht
  exact not_le_of_gt bot_lt_top ht

private def nestInput (f x : Behavior) : Behavior :=
  Algebra.comp (evalAt x) (evalAt (app (Algebra.denote .k) f))

private theorem nestInput_apply (f x k : Behavior) :
    app (nestInput f x) k = app (app k (app (Algebra.denote .k) f)) x := by
  rw [nestInput, comp_apply, evalAt_apply, evalAt_apply]

private theorem nestInput_identity (f x : Behavior) :
    app (nestInput f x) (Algebra.denote .identity) = f := by
  rw [nestInput_apply, identity_apply, k_apply]

private theorem continuationNest_input (f x : Behavior) :
    app (app continuationNest (continuationArity 0)) (nestInput f x) = app f x := by
  rw [continuationNest_apply]
  change app (nestInput f x)
    (app (Algebra.denote .k) (app (evalAt (Algebra.denote .identity)) (nestInput f x))) = _
  rw [evalAt_apply, nestInput_identity, nestInput_apply, k_apply]

/-- Nesting really can use its argument nonlinearly, beyond joining linear queries. -/
theorem continuationNest_zero_not_preservesJoin :
    ¬ PreservesJoin (app continuationNest (continuationArity 0)) := by
  let p := nestInput push (Algebra.denote .identity)
  let q := nestInput lower ⊥
  have hp : app (app continuationNest (continuationArity 0)) p = ⊥ := by
    rw [continuationNest_input, push_apply, identity_apply]
  have hq : app (app continuationNest (continuationArity 0)) q = ⊥ := by
    rw [continuationNest_input, lower_apply, bot_apply]
  have hcross : (⊤ : Behavior) ≤
      app (app continuationNest (continuationArity 0)) (p ⊔ q) := by
    rw [continuationNest_apply]
    have he' : app p (app (Algebra.denote .k) (app q (Algebra.denote .identity))) ≤
        app (p ⊔ q) (app (Algebra.denote .k)
          (app (continuationArity 0) (p ⊔ q))) := by
      apply app_mono le_sup_left
      apply app_mono le_rfl
      change app q (Algebra.denote .identity) ≤
        app (evalAt (Algebra.denote .identity)) (p ⊔ q)
      rw [evalAt_apply]
      exact app_mono le_sup_right le_rfl
    change app (nestInput push (Algebra.denote .identity))
      (app (Algebra.denote .k) (app (nestInput lower ⊥) (Algebra.denote .identity))) ≤ _ at he'
    rw [nestInput_identity, nestInput_apply, k_apply, lower_apply, identity_apply] at he'
    exact he'
  intro h
  have he := h p q
  rw [hp, hq, sup_idem] at he
  rw [he] at hcross
  exact not_le_of_gt bot_lt_top hcross

end Observation.Behavior
end Hstar
