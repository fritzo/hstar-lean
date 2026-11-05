module

public import Hstar.ExactStrictness
import Hstar.TypeClashes

/-!
# Uniform exact witnesses for a misapplied section

R S and R (S x y ...), with at least two arguments to S, have exact
generated TOP witnesses. The witness is chosen by arity before any of
the arguments, so their occurrences of R and S remain correlated.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem lowerRaiseIter_section (n : Nat) (x : Behavior) :
    app (lowerRaiseIter n).2 x = (app raise)^[n] x := by
  induction n generalizing x with
  | zero => exact identity_apply x
  | succ n ih =>
    change app (Algebra.comp (lowerRaiseIter n).2 raise) x = _
    rw [comp_apply, ih, Function.iterate_succ_apply]

theorem raise_iterate_applyList (n : Nat) (x : Behavior) (ys : List Behavior)
    (hlen : ys.length = n) : applyList ((app raise)^[n] x) ys = x := by
  induction n generalizing ys with
  | zero => have he : ys = [] := List.length_eq_zero_iff.mp hlen; subst ys; rfl
  | succ n ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      rw [Function.iterate_succ_apply', applyList]
      have he : app (app raise ((app raise)^[n] x)) y = (app raise)^[n] x := k_apply _ _
      rw [he]
      exact ih ys (Nat.succ.inj hlen)

def sectionArityClash (n : Nat) : PairData := composePair (push, pull) (lowerRaiseIter (n + 1))

theorem sectionArityClash_generated (n : Nat) : GeneratedPair (sectionArityClash n) :=
  push_pull_generated.comp (lowerRaiseIter_generated (n + 1))

theorem sectionArityClash_exact (n : Nat) :
    Algebra.comp (sectionArityClash n).1 (sectionArityClash n).2 = Algebra.denote .identity :=
  exact_composePair _ _ push_pull_pair (lowerRaiseIter_exact (n + 1))

theorem sectionArityClash_apply (n : Nat) (x : Behavior) (ys : List Behavior)
    (hlen : ys.length = n + 1) :
    app (sectionArityClash n).1 (applyList (app (sectionArityClash n).2 x) ys) = ⊤ := by
  have hs : app (sectionArityClash n).2 x = (app raise)^[n + 1] (app pull x) := by
    change app (Algebra.comp (lowerRaiseIter (n + 1)).2 pull) x = _
    rw [comp_apply, lowerRaiseIter_section]
  rw [hs, raise_iterate_applyList (n + 1) (app pull x) ys hlen]
  change app (Algebra.comp push (lowerRaiseIter (n + 1)).1) (app pull x) = ⊤
  rw [comp_apply, push_apply, lowerRaiseIter_apply, List.replicate_succ, applyList,
    pull_top, applyList_top, top_apply]

/-- The callback can use either field anywhere in the argument list. -/
theorem exactMayCovered_section_arity_clash (x : Behavior → Behavior → Behavior)
    (ys : Behavior → Behavior → List Behavior) (n : Nat)
    (hlen : ∀ r s, (ys r s).length = n + 1)
    (tail : Behavior → Behavior → List Behavior) :
    ExactMayCovered (fun r s => applyList (app r (applyList (app s (x r s)) (ys r s))) (tail r s)) := by
  intro _ _ _ _
  let p := sectionArityClash n
  refine ⟨p, sectionArityClash_generated n, sectionArityClash_exact n, ?_⟩
  change applyList (app p.1 (applyList (app p.2 (x p.1 p.2)) (ys p.1 p.2))) (tail p.1 p.2) ≠ ⊥
  rw [sectionArityClash_apply n _ _ (hlen p.1 p.2), applyList_top]
  exact _root_.top_ne_bot

theorem exactMayCovered_bare_section (tail : Behavior → Behavior → List Behavior) :
    ExactMayCovered (fun r s => applyList (app r s) (tail r s)) := by
  intro _ _ _ _
  refine ⟨(lower, raise), lower_raise_generated, lower_raise_pair, ?_⟩
  change applyList (app lower raise) (tail lower raise) ≠ ⊥
  have he : app lower raise = ⊤ := by
    rw [lower_apply]
    apply ext
    intro x
    change app (app (Algebra.denote .k) ⊤) x = app (⊤ : Behavior) x
    rw [k_apply, top_apply]
  rw [he, applyList_top]
  exact _root_.top_ne_bot

end Hstar.Observation.Behavior
