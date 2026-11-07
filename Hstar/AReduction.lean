module

public import Hstar.AApplications
public import Hstar.ScopedExpr
import Hstar.AdjointPairs
import Hstar.SemiCandidate

/-!
# Sound equations, bounds, and a sharing obstruction for A reduction

A is the supremum of Church pairs (r,s) with r ∘ s ≤ I, where I is
identity and ∘ denotes composition. A callback f denotes the binder
`A f = ABIND r s. f r s`. Bottom, top, and binary join are written ⊥, ⊤,
and ⊔. A transport g satisfies g I I = I. All statements use concrete
contextual observation semantics, including a shared witness in a binder.
-/

@[expose] public section

namespace Hstar.Term

/-- λr s. ⟨⟨r,s⟩,⟨r,s⟩⟩, duplicating one bound pair. -/
def duplicateBoundPair : Term := Expr.closeFin
  ((let p : Expr (Fin 2) := .app (.app (.const .pair) (.var 1)) (.var 0)
    (.app (.app (.const .pair) p) p : Expr (Fin 2))).bindFin.bindFin)

/-- λp q. (p K) ((q (K I)) BOT), testing components from different fields. -/
def crossBoundPairTest : Term := Expr.closeFin
  ((.app (.app (.var 1) (.const .k))
    (.app (.app (.var 0) (.const (.app .k .identity))) (.const .bottom)) :
    Expr (Fin 2)).bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

theorem aBind_instance_le (f : Behavior) (xs : List Behavior) {r s : Behavior}
    (h : Algebra.Admissible r s) :
    applyList (app (app f r) s) xs ≤ applyList (app aConstructor f) xs :=
  (aConstructor_head_le_iff f xs _).mp le_rfl r s h

/-- Moving a binder through a lambda, with k the callback after application. -/
theorem aBind_head (f x k : Behavior)
    (hk : ∀ r s, app (app k r) s = app (app (app f r) s) x) :
    app (app aConstructor f) x = app aConstructor k := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff f [x] _).mpr
    intro r s h
    change app (app (app f r) s) x ≤ app aConstructor k
    rw [← hk]
    exact aBind_instance_le k [] h
  · apply (aConstructor_head_le_iff k [] _).mpr
    intro r s h
    change app (app k r) s ≤ app (app aConstructor f) x
    rw [hk]
    exact aBind_instance_le f [x] h

theorem aBind_constant (f m : Behavior)
    (hf : ∀ r s, app (app f r) s = m) : app aConstructor f = m := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff f [] m).mpr
    intro r s _
    exact (hf r s).le
  · have h := aBind_instance_le f [] Algebra.admissible_identity
    simpa only [applyList, hf] using h

/-- Admissibility, monotonicity, and the greatest-strict-function bound. -/
theorem aBind_upper_rules {r s : Behavior} (h : Algebra.Admissible r s)
    (y y₁ y₂ : Behavior) :
    app r (app s y) ≤ y ∧ app s y₁ ⊔ app s y₂ ≤ app s (y₁ ⊔ y₂) ∧
      r ≤ div ∧ s ≤ ⊤ := by
  exact ⟨(Algebra.admissible_iff r s).mp h y,
    sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right),
    (le_div_iff_strict r).mpr (admissible_strict h), _root_.le_top⟩

/-- The semantic acceptance contract; a syntactic rewriting checker may
supply the upper-bound premise. -/
theorem aBind_accept (g x : Behavior)
    (hg : app (app g (Algebra.denote .identity)) (Algebra.denote .identity) =
      Algebra.denote .identity)
    (hupper : ∀ r s, Algebra.Admissible r s → app (app (app g r) s) x ≤ x) :
    app (app aConstructor g) x = x := by
  apply le_antisymm
  · exact (aConstructor_head_le_iff g [x] x).mpr hupper
  · have h := aBind_instance_le g [x] Algebra.admissible_identity
    simpa only [applyList, hg, identity_apply] using h

theorem aBind_fusion (g f : Behavior)
    (hg : ∀ r s, app (app g r) s = app f (Algebra.comp r s)) :
    app aConstructor g = app f (Algebra.denote .identity) := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff g [] _).mpr
    intro r s h
    change app (app g r) s ≤ _
    rw [hg]
    exact app_mono le_rfl h
  · have h := aBind_instance_le g [] Algebra.admissible_identity
    simpa only [applyList, hg, Algebra.comp_identity] using h

theorem aBind_top_of_instance (f : Behavior) (xs : List Behavior) {r s : Behavior}
    (h : Algebra.Admissible r s) (ht : applyList (app (app f r) s) xs = ⊤) :
    applyList (app aConstructor f) xs = ⊤ :=
  _root_.le_top.antisymm (ht ▸ aBind_instance_le f xs h)

/-- An exposed section at the head rejects, regardless of its arguments. -/
theorem aBind_section_head (f : Behavior) (xs : List Behavior)
    (h : ∃ ys, applyList (app (app f ⊥) ⊤) xs = applyList ⊤ ys) :
    applyList (app aConstructor f) xs = ⊤ := by
  obtain ⟨ys, h⟩ := h
  apply aBind_top_of_instance f xs safety_generated.admissible
  exact h.trans (applyList_top ys)

/-- Independent binders may choose the safety pair for the outer binder
and the strictness pair for the inner binder. -/
theorem aBind_nested_top (f k : Behavior) (xs : List Behavior)
    (hk : app (app f ⊥) ⊤ = app aConstructor k)
    (ht : applyList (app (app k div) ⊥) xs = ⊤) :
    applyList (app aConstructor f) xs = ⊤ := by
  apply aBind_top_of_instance f xs safety_generated.admissible
  rw [hk]
  exact aBind_top_of_instance k xs strictness_generated.admissible ht

/-- A section under an arbitrary argument head produces a box of TOP,
rather than making the entire binder TOP. -/
theorem aBind_argument_section (f m : Behavior)
    (hf : ∀ r s y, app (app (app f r) s) y = app y (app s m)) :
    app aConstructor f = app (app (Algebra.denote .c) (Algebra.denote .identity)) ⊤ := by
  apply ext
  intro y
  have hr : app (app (app (Algebra.denote .c) (Algebra.denote .identity)) ⊤) y =
      app y ⊤ := by
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c) _) _) y = _
    rw [Algebra.c_apply, Algebra.identity_apply]
    rfl
  rw [hr]
  apply le_antisymm
  · apply (aConstructor_head_le_iff f [y] _).mpr
    intro r s _
    change app (app (app f r) s) y ≤ _
    rw [hf]
    exact app_mono le_rfl _root_.le_top
  · have h := aBind_instance_le f [y] safety_generated.admissible
    simpa only [applyList, hf, top_apply] using h

theorem aBind_argument_section_ne_top (f m : Behavior)
    (hf : ∀ r s y, app (app (app f r) s) y = app y (app s m)) :
    app aConstructor f ≠ ⊤ := by
  intro h
  have he : app (app aConstructor f) ⊥ ≤ ⊥ := by
    apply (aConstructor_head_le_iff f [⊥] ⊥).mpr
    intro r s _
    change app (app (app f r) s) ⊥ ≤ ⊥
    rw [hf, bot_apply]
  rw [h, top_apply] at he
  exact _root_.top_ne_bot (he.antisymm _root_.bot_le)

theorem duplicateBoundPair_apply (r s : Behavior) :
    app (app (Algebra.denote .duplicateBoundPair) r) s =
      Algebra.pair (Algebra.pair r s) (Algebra.pair r s) := by
  simp only [Term.duplicateBoundPair, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem crossBoundPairTest_apply (p q : Behavior) :
    app (app (Algebra.denote .crossBoundPairTest) p) q =
      app (app p (Algebra.denote .k))
        (app (app q (Algebra.denote (.app .k .identity))) ⊥) := by
  simp only [Term.crossBoundPairTest, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom]
  rfl

private theorem pair_le_aConstructor {r s : Behavior} (h : Algebra.Admissible r s) :
    Algebra.pair r s ≤ aConstructor := by
  apply le_of_app_le
  intro f
  rw [pair_apply]
  exact aBind_instance_le f [] h

theorem aBind_duplicate_le :
    app aConstructor (Algebra.denote .duplicateBoundPair) ≤
      Algebra.pair aConstructor aConstructor := by
  apply (aConstructor_head_le_iff _ [] _).mpr
  intro r s h
  change app (app (Algebra.denote .duplicateBoundPair) r) s ≤ _
  rw [duplicateBoundPair_apply]
  exact pair_mono (pair_le_aConstructor h) (pair_le_aConstructor h)

theorem aBind_duplicate_test :
    app (app aConstructor (Algebra.denote .duplicateBoundPair))
      (Algebra.denote .crossBoundPairTest) = ⊥ := by
  apply le_antisymm _ _root_.bot_le
  apply (aConstructor_head_le_iff _ [_] ⊥).mpr
  intro r s h
  change app (app (app (Algebra.denote .duplicateBoundPair) r) s) _ ≤ ⊥
  rw [duplicateBoundPair_apply, pair_apply, crossBoundPairTest_apply, pair_apply,
    pair_apply, k_apply]
  change app r (app (app (app (app (Algebra.denote .k) (Algebra.denote .identity)) r) s) ⊥) ≤ ⊥
  rw [k_apply, identity_apply]
  exact (Algebra.admissible_iff r s).mp h ⊥

/-- Sharing is strict: independently choosing the two pairs passes the
cross-component test, whereas every shared admissible pair fails it. -/
theorem aBind_duplicate_strict :
    app aConstructor (Algebra.denote .duplicateBoundPair) <
      Algebra.pair aConstructor aConstructor := by
  refine lt_of_le_not_ge aBind_duplicate_le ?_
  intro h
  have ht : app (Algebra.pair aConstructor aConstructor)
      (Algebra.denote .crossBoundPairTest) = ⊤ := by
    have hl := pair_le_aConstructor strictness_generated.admissible
    have hr := pair_le_aConstructor safety_generated.admissible
    have hm := app_mono (pair_mono hl hr)
      (le_refl (Algebra.denote .crossBoundPairTest))
    rw [pair_apply, crossBoundPairTest_apply, pair_apply, pair_apply, k_apply] at hm
    change app div (app (app (app (app (Algebra.denote .k)
      (Algebra.denote .identity)) ⊥) ⊤) ⊥) ≤ _ at hm
    rw [k_apply, identity_apply, top_apply, div_top] at hm
    exact _root_.le_top.antisymm hm
  have he := app_mono h (le_refl (Algebra.denote .crossBoundPairTest))
  rw [ht, aBind_duplicate_test] at he
  exact _root_.top_ne_bot (he.antisymm _root_.bot_le)

end Hstar.Observation.Behavior
