module

public import Hstar.Semi.Candidate
import Hstar.AdjointPairs
import Hstar.Pair.Approximation
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Continuation pairs and evaluation retractions

The continuation seed is exact. Its pre/post lift covers projection/injection.
The existing SEMI candidate gives strictly larger, still exact sections of
evaluation at I. A greatest-partner statement is conditional on SEMI raise.
No new seed is silently added to the existing generated family.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar

namespace Term

def continuation : Term := .app .c .identity
def evalAt (m : Term) : Term := .app .continuation m
def injectAfter (r : Term) : Term := .app .c (.app .b r)

def semiContinuation : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app (.const .semiCandidate) (.var none)) (.var (some none)))))

def wideSemiContinuation : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app (.const .j) (.var (some none)))
    (.app (.app (.const .semiCandidate) (.var none)) (.var (some none))))))

end Term

namespace Observation.Behavior

open scoped Algebra

def continuation : Behavior := Algebra.denote .continuation
def evalAt (m : Behavior) : Behavior := app continuation m
def injectAfter (r : Behavior) : Behavior := app (Algebra.denote .c) (app (Algebra.denote .b) r)
def semiContinuation : Behavior := Algebra.denote .semiContinuation
def wideSemiContinuation : Behavior := Algebra.denote .wideSemiContinuation

theorem continuation_apply (x f : Behavior) : app (app continuation x) f = app f x := by
  change Algebra.denote .c ⬝ Algebra.denote .identity ⬝ x ⬝ f = f ⬝ x
  simp only [Algebra.c_apply, Algebra.identity_apply]

theorem evalAt_apply (m f : Behavior) : app (evalAt m) f = app f m := continuation_apply m f

theorem injectAfter_apply (r x f : Behavior) :
    app (app (injectAfter r) x) f = app r (app f x) := by
  change Algebra.denote .c ⬝ (Algebra.denote .b ⬝ r) ⬝ x ⬝ f = r ⬝ (f ⬝ x)
  simp only [Algebra.c_apply, Algebra.b_apply]

theorem continuation_pair_exact : Algebra.comp (evalAt (Algebra.denote .identity)) continuation =
    Algebra.denote .identity := by
  apply ext
  intro x
  rw [comp_apply, evalAt_apply, continuation_apply, identity_apply]

def continuationPair : PairData := (evalAt (Algebra.denote .identity), continuation)

theorem continuation_pair_admissible :
    Algebra.Admissible continuationPair.1 continuationPair.2 := continuation_pair_exact.le

/-- A continuation seed and existing operations implement evaluation at a section. -/
theorem continuation_lift (p : PairData) :
    composePair continuationPair (prePair (postPair p)) = (evalAt p.2, injectAfter p.1) := by
  apply Prod.ext
  · apply ext
    intro f
    change app (Algebra.comp (evalAt (Algebra.denote .identity))
      (app (Algebra.denote .cb) (app (Algebra.denote .b) p.2))) f = _
    rw [comp_apply, evalAt_apply]
    change Algebra.denote .cb ⬝ (Algebra.denote .b ⬝ p.2) ⬝ f ⬝ Algebra.denote .identity = _
    rw [Algebra.cb_apply]
    change app f (Algebra.comp p.2 (Algebra.denote .identity)) = _
    rw [Algebra.comp_identity]
    exact (evalAt_apply p.2 f).symm
  · apply ext
    intro x
    apply ext
    intro f
    change app (app (Algebra.comp
      (app (Algebra.denote .cb) (app (Algebra.denote .b) p.1)) continuation) x) f = _
    rw [comp_apply]
    change Algebra.denote .cb ⬝ (Algebra.denote .b ⬝ p.1) ⬝ (continuation ⬝ x) ⬝ f = _
    rw [Algebra.cb_apply]
    change app (app continuation x) (app (app (Algebra.denote .b) p.1) f) = _
    rw [continuation_apply, injectAfter_apply]
    exact Algebra.b_apply _ _ _

theorem evalAt_section_admissible {r t : Behavior} (h : Algebra.Admissible r t) :
    Algebra.Admissible (evalAt t) (injectAfter r) := by
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app (evalAt t) (app (injectAfter r) x) ≤ x
  rw [evalAt_apply, injectAfter_apply]
  exact (Algebra.admissible_iff _ _).mp h x

/-- The advisor's projection/injection pair is below one derived sound pair. -/
theorem projection_injection_le_continuation_lift :
    Algebra.pair (evalAt (Algebra.denote .k)) (injectAfter push) ≤
      Algebra.pair (composePair continuationPair (prePair (postPair (push, pull)))).1
        (composePair continuationPair (prePair (postPair (push, pull)))).2 := by
  rw [continuation_lift]
  apply pair_mono ?_ le_rfl
  change app continuation (Algebra.denote .k) ≤ app continuation pull
  apply app_mono le_rfl
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.denote .k) x ≤ app pull x
  rw [pull_apply]
  exact le_sup_left

theorem semiContinuation_apply (x f : Behavior) :
    app (app semiContinuation x) f = app (app semiCandidate f) x := by
  change Algebra.denote .semiContinuation ⬝ x ⬝ f = _
  simp only [Term.semiContinuation, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, denote_semiCandidate]
  rfl

theorem wideSemiContinuation_apply (x f : Behavior) :
    app (app wideSemiContinuation x) f = x ⊔ app (app semiCandidate f) x := by
  change Algebra.denote .wideSemiContinuation ⬝ x ⬝ f = _
  simp only [Term.wideSemiContinuation, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, Algebra.j_apply, denote_semiCandidate]
  rfl

theorem semiContinuation_exact : Algebra.comp (evalAt (Algebra.denote .identity))
    semiContinuation = Algebra.denote .identity := by
  apply ext
  intro x
  rw [comp_apply, evalAt_apply, semiContinuation_apply, semiCandidate_identity, identity_apply]

theorem wideSemiContinuation_exact : Algebra.comp (evalAt (Algebra.denote .identity))
    wideSemiContinuation = Algebra.denote .identity := by
  apply ext
  intro x
  simp only [comp_apply, evalAt_apply, wideSemiContinuation_apply, semiCandidate_identity,
    identity_apply, sup_idem]

theorem continuation_le_semiContinuation : continuation ≤ semiContinuation := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro f
  change app (app continuation x) f ≤ app (app semiContinuation x) f
  rw [continuation_apply, semiContinuation_apply]
  exact app_mono (semiCandidate_extensive f) le_rfl

theorem semiContinuation_le_wide : semiContinuation ≤ wideSemiContinuation := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro f
  change app (app semiContinuation x) f ≤ app (app wideSemiContinuation x) f
  rw [wideSemiContinuation_apply, semiContinuation_apply]
  exact le_sup_right

theorem semiContinuation_at_K (x : Behavior) :
    app (app semiContinuation x) (Algebra.denote .k) = ⊤ := by
  rw [semiContinuation_apply]
  have hk : app semiCandidate (Algebra.denote .k) = ⊤ := by
    simpa only [power, Algebra.comp_identity, raise] using semiCandidate_raise_power 0
  rw [hk, top_apply]

theorem semiContinuation_not_le_continuation : ¬ semiContinuation ≤ continuation := by
  intro h
  have he := app_mono (app_mono h (le_rfl : (⊥ : Behavior) ≤ ⊥))
    (le_rfl : Algebra.denote (.k : Term) ≤ Algebra.denote .k)
  rw [semiContinuation_at_K, continuation_apply, k_bot] at he
  exact not_le_of_gt bot_lt_top he

/-- Under SEMI raise, evaluation at I has an explicit greatest admissible section. -/
theorem evalAt_identity_greatest_section_of_raise
    (raise : ∀ f : Behavior, ¬ f ≤ Algebra.denote .identity → app semiCandidate f = ⊤)
    (t : Behavior) :
    Algebra.Admissible (evalAt (Algebra.denote .identity)) t ↔ t ≤ wideSemiContinuation := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro x
    apply Algebra.le_of_app_le
    intro f
    change app (app t x) f ≤ app (app wideSemiContinuation x) f
    rw [wideSemiContinuation_apply]
    by_cases hf : f ≤ Algebra.denote .identity
    · have hx := (Algebra.admissible_iff _ _).mp h x
      change app (evalAt (Algebra.denote .identity)) (app t x) ≤ x at hx
      rw [evalAt_apply] at hx
      exact ((app_mono le_rfl hf).trans hx).trans le_sup_left
    · rw [raise f hf, top_apply, sup_top_eq]
      exact _root_.le_top
  · intro h
    exact Algebra.admissible_mono wideSemiContinuation_exact.le le_rfl h

end Observation.Behavior
end Hstar
