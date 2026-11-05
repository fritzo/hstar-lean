module

public import Hstar.Bohm
public import Hstar.SemiCandidate
import Hstar.BohmCover
import Hstar.Div
import Hstar.SemiJoin
import Hstar.StrictPairCompleteness
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Finite generated clash witnesses for SEMI

A clash certificate is an actual generated conjugation giving TOP.
Certificates lift through both sides of function space. Completeness of
these certificates on finite normal trees is a sufficient, still open,
canonical separation theorem for SEMI raise.
-/

@[expose] public section

namespace Hstar.Term

/-- λh x. h (x (h x)). -/
def mixedFeedback : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.var (some none)) (.app (.var none) (.app (.var (some none)) (.var none))))))

end Hstar.Term

namespace Hstar.Observation.Behavior

open scoped Algebra

def pairConjugate (p : PairData) (f : Behavior) : Behavior :=
  Algebra.comp p.1 (Algebra.comp f p.2)

def GeneratedClash (f : Behavior) : Prop :=
  ∃ p, GeneratedPair p ∧ pairConjugate p f = ⊤

theorem pairConjugate_comp (p q : PairData) (f : Behavior) :
    pairConjugate (composePair p q) f = pairConjugate p (pairConjugate q f) := by
  apply ext
  intro x
  simp only [pairConjugate, composePair, comp_apply]

theorem pairConjugate_post (p : PairData) (f : Behavior) :
    pairConjugate (postPair p) (app (Algebra.denote .b) f) =
      app (Algebra.denote .b) (pairConjugate p f) := by
  apply ext
  intro g
  apply ext
  intro x
  simp only [pairConjugate, comp_apply]
  change Algebra.denote .b ⬝ p.1 ⬝
    (Algebra.denote .b ⬝ f ⬝ (Algebra.denote .b ⬝ p.2 ⬝ g)) ⬝ x =
      Algebra.denote .b ⬝ pairConjugate p f ⬝ g ⬝ x
  simp only [Algebra.b_apply, pairConjugate, Algebra.comp_apply]

theorem pairConjugate_pre (p : PairData) (f : Behavior) :
    pairConjugate (prePair p) (app (Algebra.denote .cb) f) =
      app (Algebra.denote .cb) (pairConjugate p f) := by
  apply ext
  intro g
  apply ext
  intro x
  simp only [pairConjugate, comp_apply]
  change Algebra.denote .cb ⬝ p.2 ⬝
    (Algebra.denote .cb ⬝ f ⬝ (Algebra.denote .cb ⬝ p.1 ⬝ g)) ⬝ x =
      Algebra.denote .cb ⬝ pairConjugate p f ⬝ g ⬝ x
  simp only [Algebra.cb_apply, pairConjugate, Algebra.comp_apply]

theorem post_top : app (Algebra.denote .b) (⊤ : Behavior) = ⊤ := by
  apply ext
  intro g
  apply ext
  intro x
  change Algebra.denote .b ⬝ (⊤ : Behavior) ⬝ g ⬝ x = _
  rw [Algebra.b_apply]
  change app ⊤ (app g x) = app (app ⊤ g) x
  rw [top_apply, top_apply, top_apply]

theorem pullAction_pre_top : app pullAction (app (Algebra.denote .cb) (⊤ : Behavior)) = ⊤ := by
  apply ext
  intro x
  rw [pullAction_at]
  change Algebra.denote .cb ⬝ (⊤ : Behavior) ⬝ app pull x ⬝ ⊥ = app ⊤ x
  rw [Algebra.cb_apply]
  change app (app pull x) (app ⊤ ⊥) = app ⊤ x
  rw [top_apply, pull_top, top_apply]

theorem GeneratedClash.raise {f : Behavior} (h : GeneratedClash f) : app semiCandidate f = ⊤ := by
  obtain ⟨p, hp, he⟩ := h
  have hs : app semiStep f ≤ app semiCandidate f :=
    (app_mono le_rfl (semiCandidate_extensive f)).trans (map_closure_le semiStep f)
  have hc := (hp.conjugation_le f).trans hs
  change pairConjugate p f ≤ app semiCandidate f at hc
  rw [he] at hc
  exact _root_.le_top.antisymm hc

theorem GeneratedClash.post {f : Behavior} (h : GeneratedClash f) :
    GeneratedClash (app (Algebra.denote .b) f) := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨postPair p, hp.post, by rw [pairConjugate_post, he, post_top]⟩

theorem GeneratedClash.pre {f : Behavior} (h : GeneratedClash f) :
    GeneratedClash (app (Algebra.denote .cb) f) := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨composePair (push, pull) (prePair p), push_pull_generated.comp hp.pre, ?_⟩
  rw [pairConjugate_comp, pairConjugate_pre, he]
  exact (pullAction_apply _).symm.trans pullAction_pre_top

theorem GeneratedClash.mono {f g : Behavior} (h : GeneratedClash f) (hfg : f ≤ g) :
    GeneratedClash g := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p, hp, _root_.le_top.antisymm ?_⟩
  rw [← he]
  exact Algebra.comp_mono le_rfl (Algebra.comp_mono hfg le_rfl)

theorem GeneratedClash.of_conjugate {p : PairData} {f : Behavior}
    (hp : GeneratedPair p) (h : GeneratedClash (pairConjugate p f)) : GeneratedClash f := by
  obtain ⟨q, hq, he⟩ := h
  exact ⟨composePair q p, hq.comp hp, by rw [pairConjugate_comp, he]⟩

theorem pullAction_diagonal :
    app pullAction (app (Algebra.denote .w) (Algebra.denote .identity)) = ⊤ := by
  apply ext
  intro x
  have hne : app pull x ≠ ⊥ := by
    intro h
    have ht := pull_top x
    rw [h, bot_apply] at ht
    exact _root_.bot_ne_top ht
  have hd := div_eq_top_of_ne_bot hne
  have hpull (y : Behavior) : app (app pull x) y = x ⊔ app div y := by
    rw [pull_apply, sup_app, k_apply]
  rw [pullAction_at]
  change Algebra.denote .w ⬝ Algebra.denote .identity ⬝ app pull x ⬝ ⊥ = app ⊤ x
  rw [Algebra.w_apply, Algebra.identity_apply]
  change app (app (app pull x) (app pull x)) ⊥ = app ⊤ x
  rw [hpull, hd, sup_top_eq, top_apply, top_apply]

theorem diagonal_generatedClash :
    GeneratedClash (app (Algebra.denote .w) (Algebra.denote .identity)) :=
  ⟨(push, pull), push_pull_generated, (pullAction_apply _).symm.trans pullAction_diagonal⟩

/-- In particular, duplication hidden in a function argument is raised. -/
theorem semiCandidate_pre_diagonal :
    app semiCandidate
      (app (Algebra.denote .cb) (app (Algebra.denote .w) (Algebra.denote .identity))) = ⊤ :=
  diagonal_generatedClash.pre.raise

def mixedFeedback : Behavior := Algebra.denote .mixedFeedback

theorem mixedFeedback_apply (h x : Behavior) :
    app (app mixedFeedback h) x = app h (app x (app h x)) := by
  change Algebra.denote .mixedFeedback ⬝ h ⬝ x = _
  simp only [Term.mixedFeedback, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

private theorem pre_at (f g x : Behavior) :
    app (app (app (Algebra.denote .cb) f) g) x = app g (app f x) :=
  Algebra.cb_apply f g x

private theorem pull_at (x y : Behavior) : app (app pull x) y = x ⊔ app div y := by
  rw [pull_apply, sup_app, k_apply]

private theorem div_value_apply (x y : Behavior) : app (app div x) y = app div x := by
  rcases div_range x with h | h
  · rw [h, bot_apply]
  · rw [h, top_apply]

theorem mixedFeedback_specialize (h x : Behavior) :
    app (app (pairConjugate (prePair (push, pull)) mixedFeedback) h) x =
      app h (app push (app (app pull x) (app h x))) := by
  rw [pairConjugate, comp_apply, comp_apply]
  change app (app (app (Algebra.denote .cb) pull)
    (app mixedFeedback (app (app (Algebra.denote .cb) push) h))) x = _
  rw [pre_at, mixedFeedback_apply, pre_at, pre_at, push_pull]

/-- A shared head variable is handled by contravariant specialization. -/
theorem mixedFeedback_checked_eq_div :
    pairConjugate (push, pull)
      (pairConjugate (prePair (push, pull)) mixedFeedback) = div := by
  apply ext
  intro x
  rw [pairConjugate, comp_apply, comp_apply, push_apply, mixedFeedback_specialize,
    pull_bot, pull_at, pull_at, bot_sup_eq, push_apply, div_value_apply, div_idempotent]
  exact sup_eq_right.mpr (le_div x)

theorem pullAction_div : app pullAction div = ⊤ := by
  apply ext
  intro x
  have hne : app pull x ≠ ⊥ := by
    intro h
    have ht := pull_top x
    rw [h, bot_apply] at ht
    exact _root_.bot_ne_top ht
  rw [pullAction_at, div_eq_top_of_ne_bot hne, top_apply, top_apply]

theorem mixedFeedback_generatedClash : GeneratedClash mixedFeedback := by
  let p := composePair (push, pull) (composePair (push, pull) (prePair (push, pull)))
  refine ⟨p, push_pull_generated.comp (push_pull_generated.comp push_pull_generated.pre), ?_⟩
  dsimp only [p]
  rw [pairConjugate_comp, pairConjugate_comp, mixedFeedback_checked_eq_div]
  exact (pullAction_apply _).symm.trans pullAction_div

theorem semiCandidate_mixedFeedback : app semiCandidate mixedFeedback = ⊤ :=
  mixedFeedback_generatedClash.raise

/-- Outer arity checks alone miss the finite normal term λh x. h (x x). -/
theorem headCheck_pre_diagonal_ne_top :
    app headCheck
      (app (Algebra.denote .cb) (app (Algebra.denote .w) (Algebra.denote .identity))) ≠ ⊤ := by
  let d : Behavior := app (Algebra.denote .w) (Algebra.denote .identity)
  let f : Behavior := app (Algebra.denote .cb) d
  have hd (x : Behavior) : app d x = app x x := by
    change Algebra.denote .w ⬝ Algebra.denote .identity ⬝ x = _
    rw [Algebra.w_apply, Algebra.identity_apply]
    rfl
  have hf (g x : Behavior) : app (app f g) x = app g (app d x) := by
    exact Algebra.cb_apply d g x
  have hr : app raiseAction f = Algebra.denote .identity := by
    apply ext
    intro x
    rw [raiseAction_at, hf, hd, top_apply, identity_apply]
    exact k_apply x ⊤
  have hp : app pullAction f = Algebra.denote .identity := by
    apply ext
    intro x
    rw [pullAction_at, hf, hd, bot_apply, pull_bot, identity_apply]
  have hrs : app raiseAction (f ⊔ Algebra.denote .identity) = Algebra.denote .identity := by
    rw [raiseAction_apply, conjugation_join lower_preservesJoin,
      ← raiseAction_apply, ← raiseAction_apply, hr, raiseAction_identity, sup_idem]
  have hps : app pullAction (f ⊔ Algebra.denote .identity) = Algebra.denote .identity := by
    rw [pullAction_apply, conjugation_join push_preservesJoin,
      ← pullAction_apply, ← pullAction_apply, hp, pullAction_identity, sup_idem]
  have hu : app headCheck f ≤ f ⊔ Algebra.denote .identity := by
    apply closure_le headStep le_sup_left
    rw [headStep, sup_app, hrs, hps, sup_idem]
    exact le_sup_right
  have hz : app (f ⊔ Algebra.denote .identity) ⊥ = ⊥ := by
    rw [sup_app, identity_apply]
    have hb : app f ⊥ = ⊥ := by
      apply ext
      intro x
      rw [hf, bot_apply, bot_apply]
    rw [hb, sup_idem]
  intro h
  change app headCheck f = ⊤ at h
  have ht := app_mono hu (le_rfl : (⊥ : Behavior) ≤ ⊥)
  rw [h, top_apply, hz] at ht
  exact not_le_of_gt bot_lt_top ht

/-- The precise finite-tree separation obligation sufficient for full SEMI raise. -/
theorem semi_raise_of_bohm_clashes
    (h : ∀ b : Bohm 0, ¬ b.denote Fin.elim0 ≤ Algebra.denote .identity →
      GeneratedClash (b.denote Fin.elim0))
    (f : Behavior) (hf : ¬ f ≤ Algebra.denote .identity) : app semiCandidate f = ⊤ := by
  have hn : ¬ ∀ b : Bohm 0, b.denote Fin.elim0 ≤ f →
      b.denote Fin.elim0 ≤ Algebra.denote .identity := by
    intro hall
    apply hf
    induction f using Quotient.inductionOn with | h f
    change Less f (.ofTerm .identity)
    apply bohm_density
    intro b hb
    simpa only [← denote_eq] using hall b hb
  push Not at hn
  obtain ⟨b, hbf, hbi⟩ := hn
  have ht := app_mono (le_rfl : semiCandidate ≤ semiCandidate) hbf
  rw [(h b hbi).raise] at ht
  exact _root_.le_top.antisymm ht

end Hstar.Observation.Behavior
