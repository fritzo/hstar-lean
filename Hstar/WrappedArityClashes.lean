module

public import Hstar.ExactCallbacks
import Hstar.BohmStrictness
import Hstar.ExactArityClashes
import Hstar.HeadReadback

/-!
# Arity clashes across arbitrary binders

If an argument to R has k leading binders and then calls S with one
payload and j further arguments, k ≠ j has a uniform exact witness.
Payloads, arguments, and pending arguments may all use the same pair.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem postIter_retraction_applyList (n : Nat) (p : PairData) (f : Behavior)
    (xs : List Behavior) (hlen : xs.length = n) :
    applyList (app (postIter n p).1 f) xs = app p.1 (applyList f xs) := by
  induction n generalizing f xs with
  | zero => have he : xs = [] := List.length_eq_zero_iff.mp hlen; subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs =>
      change applyList (app (app (app (Algebra.denote .b) (postIter n p).1) f) x) xs = _
      have he : app (app (app (Algebra.denote .b) (postIter n p).1) f) x =
          app (postIter n p).1 (app f x) := Algebra.b_apply _ _ _
      rw [he]
      exact ih (app f x) xs (Nat.succ.inj hlen)

theorem postPull_partial_ne_bot (n : Nat) (x : Behavior) (xs : List Behavior)
    (hlen : xs.length ≤ n) : applyList (app (postIter n (push, pull)).2 x) xs ≠ ⊥ := by
  intro hz
  have hn := pull_ne_bot (applyList x (xs ++ List.replicate (n - xs.length) ⊤))
  apply hn
  have hl : (xs ++ List.replicate (n - xs.length) (⊤ : Behavior)).length = n := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [← postIter_section_applyList n (push, pull) x _ hl, applyList_append, hz, applyList_bot]

/-- A semantic spine law allows all bound variables and both pair fields in
the payload and further arguments. Only their number is fixed. -/
def SectionSpine (f : PairData → Behavior) (k j : Nat) : Prop :=
  ∀ p xs, xs.length = k → ∃ x ys, ys.length = j ∧
    applyList (f p) xs = applyList (app p.2 x) ys

theorem SectionSpine.too_many {f : PairData → Behavior} {k j : Nat}
    (h : SectionSpine f k j) (hkj : k < j) :
    ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      app p.1 (f p) = ⊤ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkj
  let base := sectionArityClash d
  let p := postIter k base
  refine ⟨p, postIter_generated k (sectionArityClash_generated d),
    postIter_exact k (sectionArityClash_exact d), ?_⟩
  apply eq_of_applyList_ofFn k
  intro env
  let xs := List.ofFn env
  have hx : xs.length = k := List.length_ofFn
  rw [applyList_top]
  change applyList (app (postIter k base).1 (f p)) xs = ⊤
  rw [postIter_retraction_applyList k base _ xs hx]
  obtain ⟨x, ys, hy, he⟩ := h p xs hx
  rw [he]
  have htake : (ys.take k).length = k := by rw [List.length_take, hy]; omega
  have hdrop : (ys.drop k).length = d + 1 := by rw [List.length_drop, hy]; omega
  rw [← List.take_append_drop k ys, applyList_append]
  change app base.1 (applyList (applyList (app (postIter k base).2 x) (ys.take k)) (ys.drop k)) = ⊤
  rw [postIter_section_applyList k base x _ htake]
  exact sectionArityClash_apply d _ _ hdrop

theorem SectionSpine.too_few {f : PairData → Behavior} {k j : Nat}
    (h : SectionSpine f k j) (hjk : j < k) (tail : PairData → List Behavior)
    (m : Nat) (hm : ∀ p, (tail p).length = m) :
    ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      applyList (app p.1 (f p)) (tail p) ≠ ⊥ := by
  let n := m + k
  let p := postIter n (push, pull)
  refine ⟨p, postIter_generated n push_pull_generated, postIter_exact n push_pull_pair, ?_⟩
  let xs := tail p ++ List.replicate k (⊤ : Behavior)
  let zs := xs ++ [⊥]
  have hx : xs.length = n := by simp only [xs, List.length_append, List.length_replicate, hm]; rfl
  have hz : zs.length = n + 1 := by simp only [zs, List.length_append, List.length_singleton, hx]
  have htake : (zs.take k).length = k := by rw [List.length_take, hz]; omega
  obtain ⟨x, ys, hy, he⟩ := h p (zs.take k) htake
  have hshort : (ys ++ zs.drop k).length ≤ n := by
    simp only [List.length_append, hy, List.length_drop, hz, n]
    omega
  have hn : applyList (f p) zs ≠ ⊥ := by
    rw [← List.take_append_drop k zs, applyList_append, he, ← applyList_append]
    exact postPull_partial_ne_bot n x _ hshort
  have hc : applyList (app p.1 (f p)) xs = applyList (f p) zs := by
    change applyList (app (postIter n (push, pull)).1 (f p)) xs = _
    rw [postIter_retraction_applyList n (push, pull) (f p) xs hx]
    change app push (applyList (f p) xs) = _
    rw [push_apply]
    change _ = applyList (f p) (xs ++ [⊥])
    exact (applyList_append (f p) xs [⊥]).symm
  intro hb
  apply hn
  rw [← hc]
  change applyList (app p.1 (f p)) (tail p ++ List.replicate k ⊤) = ⊥
  rw [applyList_append, hb, applyList_bot]

theorem exactMayCovered_wrapped_section_clash (f : PairData → Behavior) (k j : Nat)
    (h : SectionSpine f k j) (hne : k ≠ j) (tail : PairData → List Behavior)
    (m : Nat) (hm : ∀ p, (tail p).length = m) :
    ExactMayCovered (fun r sec => applyList (app r (f (r, sec))) (tail (r, sec))) := by
  intro _ _ _ _
  rcases lt_or_gt_of_ne hne with hk | hj
  · obtain ⟨p, hp, he, hh⟩ := h.too_many hk
    refine ⟨p, hp, he, ?_⟩
    change applyList (app p.1 (f p)) (tail p) ≠ ⊥
    rw [hh, applyList_top]
    exact _root_.top_ne_bot
  · exact h.too_few hj tail m hm

/-- In the balanced case, a payload already exposed as TOP at the bound
variables has a uniform witness too. A bound-variable head in the payload
satisfies this premise regardless of all its argument values. -/
theorem wrapped_section_top_payload (f : PairData → Behavior) (k : Nat)
    (h : ∀ p, ∃ ys : List Behavior, ys.length = k ∧
      applyList (f p) (List.replicate k ⊤) = applyList (app p.2 ⊤) ys) :
    ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      app p.1 (f p) = ⊤ := by
  let p := lowerRaiseIter k
  refine ⟨p, lowerRaiseIter_generated k, lowerRaiseIter_exact k, ?_⟩
  rw [lowerRaiseIter_apply]
  obtain ⟨ys, hy, he⟩ := h p
  rw [he, lowerRaiseIter_section, raise_iterate_applyList k ⊤ ys hy]

end Hstar.Observation.Behavior
