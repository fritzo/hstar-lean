module

public import Hstar.A.Applications
public import Hstar.AlgebraicCasts
import Hstar.A.Leastness
import Hstar.AdjointPairs

/-!
# A strict enlargement satisfying the core A bound and composition test

The finite term P f = f E (K ⊔ f ⊥ ⊤), with E x = x ⊥, gives
U = A ⊔ P strictly above A. Here I is identity, K x y = x, B r s is
composition, and ⊥, ⊤, ⊔ denote bottom, top, and binary join.
U B = I and U f ≤ f DIV ⊤, where DIV is the greatest strict function.

A correlated callback separates U from A. Consequently U fails the current
argument-position inequality, formalized by ProodNatural. This is an
independence example for the two core conditions, not a model of all of
a.theory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4000

namespace Hstar.Observation.Behavior.ALeastnessExample

def i : Behavior := Algebra.denote .identity
def k : Behavior := Algebra.denote .k
def b : Behavior := Algebra.denote .b
def z : Behavior := app k (app k i)
def e : Behavior := evalAt ⊥

def pTerm : Term := Expr.closeFin
  ((.app (.app (.var 0) (.const (.evalAt .bottom)))
    (.app (.app (.const .j) (.const .k))
      (.app (.app (.var 0) (.const .bottom)) (.const .top))) : Expr (Fin 1)).bindFin)

def p : Behavior := Algebra.denote pTerm
def u : Behavior := aConstructor ⊔ p

theorem p_apply (f : Behavior) : app p f = app (app f e) (k ⊔ app (app f ⊥) ⊤) := by
  have he : (Algebra.denote (.evalAt .bottom) : Behavior) = e := by
    change app (Algebra.denote .continuation) (Algebra.denote .bottom) = app continuation ⊥
    rw [denote_bottom]
    rfl
  simp only [p, pTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom, denote_top, Algebra.j_apply, he]
  rfl

theorem p_b : app p b = i := by
  rw [p_apply]
  have hb : app (app b ⊥) ⊤ = ⊥ := by
    apply ext
    intro x
    change app (Algebra.comp ⊥ ⊤) x = app ⊥ x
    rw [comp_apply, bot_apply, bot_apply]
  rw [hb, sup_bot_eq]
  apply ext
  intro x
  change app (Algebra.comp e k) x = app (Algebra.denote .identity) x
  rw [comp_apply, e, evalAt_apply, k, k_apply, identity_apply]

theorem p_upper (f : Behavior) : app p f ≤ app (app f div) ⊤ := by
  rw [p_apply]
  apply app_mono _ _root_.le_top
  apply app_mono le_rfl
  apply (le_div_iff_strict _).mpr
  rw [e, evalAt_apply, bot_apply]

theorem a_b : app aConstructor b = i := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff b [] i).mpr
    intro r s h
    exact h
  · have h := (aConstructor_head_le_iff b [] (app aConstructor b)).mp le_rfl
      (Algebra.denote .identity) (Algebra.denote .identity) Algebra.admissible_identity
    change Algebra.comp (Algebra.denote .identity) (Algebra.denote .identity) ≤ _ at h
    rwa [Algebra.identity_comp] at h

theorem u_b : app u b = i := by
  rw [u, sup_app, a_b, p_b, sup_idem]

theorem u_upper (f : Behavior) : app u f ≤ app (app f div) ⊤ := by
  rw [u, sup_app]
  apply sup_le _ (p_upper f)
  apply (aConstructor_head_le_iff f [] (app (app f div) ⊤)).mpr
  intro r s h
  exact app_mono (app_mono le_rfl ((le_div_iff_strict r).mpr (admissible_strict h)))
    _root_.le_top

def cTerm : Term := Expr.closeFin
  ((.app (.app (.const .j) (.const (.app .k (.app .k .identity))))
    (.app (.app (.const .b) (.var 1)) (.var 0)) : Expr (Fin 2)).bindFin.bindFin)
def c : Behavior := Algebra.denote cTerm

theorem c_apply (r s : Behavior) : app (app c r) s = z ⊔ Algebra.comp r s := by
  simp only [c, cTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, Algebra.j_apply]
  rfl

theorem a_c : app aConstructor c = z ⊔ i := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff c [] (z ⊔ i)).mpr
    intro r s h
    change app (app c r) s ≤ z ⊔ i
    rw [c_apply]
    exact sup_le_sup_left h z
  · have h := (aConstructor_head_le_iff c [] (app aConstructor c)).mp le_rfl
      (Algebra.denote .identity) (Algebra.denote .identity) Algebra.admissible_identity
    change app (app c (Algebra.denote .identity)) (Algebra.denote .identity) ≤ _ at h
    rw [c_apply, Algebra.identity_comp] at h
    exact h

def observe (v : Behavior) : Behavior := app (app (app v ⊥) ⊤) ⊥

theorem a_c_observe : observe (app aConstructor c) = ⊥ := by
  rw [a_c]
  simp only [observe, sup_app, z, k, i, k_apply, identity_apply, bot_apply, sup_idem]

theorem p_c_observe : observe (app p c) = ⊤ := by
  rw [p_apply, c_apply, c_apply]
  have hzero : Algebra.comp (⊥ : Behavior) ⊤ = ⊥ := by
    apply ext
    intro x
    rw [comp_apply, bot_apply, bot_apply]
  rw [hzero, sup_bot_eq]
  simp only [observe, sup_app, z, e, k, i, comp_apply, evalAt_apply,
    k_apply, identity_apply, top_apply, sup_top_eq, bot_sup_eq]

theorem a_lt_u : aConstructor < u := by
  apply lt_of_le_of_ne (show aConstructor ≤ u from le_sup_left)
  intro h
  have he := congrArg (fun t => observe (app t c)) h
  change observe (app aConstructor c) = observe (app (aConstructor ⊔ p) c) at he
  rw [sup_app] at he
  simp only [observe, sup_app] at he
  change observe (app aConstructor c) = observe (app aConstructor c) ⊔ observe (app p c) at he
  rw [a_c_observe, p_c_observe, bot_sup_eq] at he
  exact bot_ne_top he

theorem not_proodNatural : ¬ ProodNatural u := by
  intro hn
  have h := le_aConstructor_of_comp_natural u_b.le hn
  exact (not_le_of_gt a_lt_u) h

/-- The strict enlargement satisfies composition and pair inclusion,
and fails product naturality. -/
theorem naturality_clause_independent :
    ∃ a : Behavior, app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧
      (∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ a) ∧ ¬ ProodNatural a :=
  ⟨u, u_b.le, fun r s h => (aSpec_aConstructor.2.2 r s h).trans le_sup_left, not_proodNatural⟩

/-- The callback bound itself satisfies product naturality and contains
every admissible pair. Its composition test fails. -/
theorem composition_clause_independent :
    ∃ a : Behavior, (∀ f, app a f ≤ app (app f div) ⊤) ∧ ProodNatural a ∧
      (∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ a) ∧
      ¬ app a (Algebra.denote .b) ≤ Algebra.denote .identity := by
  refine ⟨Algebra.pair div ⊤, fun f => (Behavior.pair_apply div ⊤ f).le,
    ProodNatural.pair _ _, ?_, ?_⟩
  · intro r s h
    apply Algebra.le_of_app_le
    intro f
    change app (Algebra.pair r s) f ≤ app (Algebra.pair div ⊤) f
    rw [Behavior.pair_apply, Behavior.pair_apply]
    exact app_mono (app_mono le_rfl ((le_div_iff_strict r).mpr (admissible_strict h))) _root_.le_top
  · intro h
    rw [Behavior.pair_apply] at h
    have ht := app_mono h (le_refl (⊥ : Behavior))
    change app (Algebra.comp div ⊤) ⊥ ≤ app (Algebra.denote .identity) ⊥ at ht
    rw [Behavior.comp_apply, top_apply, div_top, Behavior.identity_apply] at ht
    exact (not_le_of_gt bot_lt_top) ht

/-- Bottom satisfies the three upper conditions and omits the identity pair. -/
theorem inclusion_clause_independent :
    ∃ a : Behavior, (∀ f, app a f ≤ app (app f div) ⊤) ∧
      app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧ ProodNatural a ∧
      ¬ (∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ a) := by
  refine ⟨⊥, fun f => (bot_apply f).le.trans _root_.bot_le,
    (bot_apply _).le.trans _root_.bot_le, ProodNatural.bot, ?_⟩
  intro h
  let i : Behavior := Algebra.denote .identity
  have ht := app_mono (h i i Algebra.admissible_identity) (le_refl (⊤ : Behavior))
  rw [Behavior.pair_apply, bot_apply, top_apply, top_apply] at ht
  exact (not_le_of_gt bot_lt_top) ht

end Hstar.Observation.Behavior.ALeastnessExample
