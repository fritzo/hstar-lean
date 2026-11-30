module

public import Hstar.JointStrictness
import Hstar.GenericHeadTests
import Hstar.Pair.JoinObstruction
import Hstar.ZeroCompositeDensity

/-!
# Pairs on which every definable function distributes over join

`UniversallyAdditive a b` means `f (a ⊔ b) = f a ⊔ f b` for every concrete
behavior `f`. Comparable pairs have this property, but comparability is not
necessary. The two Church pairs of TOP and BOT in opposite orders provide
an incomparable example. Replacing TOP by identity destroys the property.

The proof uses finite solvability traces and the impossibility of strict
conjunction on two independent unrestricted holes. All functions here are
concrete behaviors, hence have finite S/K/J representatives.
-/

@[expose] public section

namespace Hstar.Observation

namespace Behavior

def UniversallyAdditive (a b : Behavior) : Prop :=
  ∀ f : Behavior, app f (a ⊔ b) = app f a ⊔ app f b

theorem universallyAdditive_of_le {a b : Behavior} (h : a ≤ b) :
    UniversallyAdditive a b := by
  intro f
  rw [sup_eq_right.mpr h, sup_eq_right.mpr (app_mono le_rfl h)]

/-- Equality for every function is equivalent to the absence of a unary
convergence test requiring mixed choices. -/
theorem universallyAdditive_iff (a b : Behavior) :
    UniversallyAdditive a b ↔ ∀ g : Behavior,
      app g (a ⊔ b) ≠ ⊥ → app g a ≠ ⊥ ∨ app g b ≠ ⊥ := by
  classical
  constructor
  · intro h g hg
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.mp hn
    rw [not_not] at ha hb
    rw [h g, ha, hb, sup_idem] at hg
    exact hg rfl
  · intro h f
    apply le_antisymm
    · apply (traces_le_iff _ _).mp
      intro args hh
      rw [traces_sup]
      have hn : app (Algebra.comp (stackMap (args.map ofCode)) f) (a ⊔ b) ≠ ⊥ := by
        rw [comp_apply, stackMap_apply]
        exact (trace_iff_applyList_ne_bot _ _).mp hh
      rcases h _ hn with ha | hb
      · rw [comp_apply, stackMap_apply] at ha
        exact Or.inl ((trace_iff_applyList_ne_bot _ _).mpr ha)
      · rw [comp_apply, stackMap_apply] at hb
        exact Or.inr ((trace_iff_applyList_ne_bot _ _).mpr hb)
    · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem not_universallyAdditive_iff (a b : Behavior) :
    ¬ UniversallyAdditive a b ↔ ∃ g : Behavior,
      app g (a ⊔ b) ≠ ⊥ ∧ app g a = ⊥ ∧ app g b = ⊥ := by
  classical
  rw [universallyAdditive_iff]
  simp only [not_forall, not_or, ne_eq, not_not, exists_prop]

end Behavior

namespace HeadExpr

private def applyCodes {α : Type} (c : HeadExpr α) (args : List Code) : HeadExpr α :=
  args.foldl (fun f x => .app f (.const x)) c

private theorem eval_applyCodes {α : Type} (c : HeadExpr α) (args : List Code)
    (env : α → Behavior) :
    (c.applyCodes args).eval env = Behavior.applyList (c.eval env) (args.map Behavior.ofCode) := by
  induction args generalizing c with
  | nil => rfl
  | cons x xs ih => exact ih (.app c (.const x))

/-- Any finite program at two TOP holes is the join of its values at the
two environments with one BOT hole. This is an equality of full behaviors. -/
theorem eval_top_eq_sup_killed (c : HeadExpr (Fin 2)) :
    c.eval (fun _ => ⊤) = c.eval (killedEnv 0) ⊔ c.eval (killedEnv 1) := by
  apply le_antisymm
  · apply (Behavior.traces_le_iff _ _).mp
    intro args ha
    rw [Behavior.traces_sup]
    by_contra h
    have hn := not_or.mp h
    have hz (i : Fin 2) : (c.applyCodes args).eval (killedEnv i) = ⊥ := by
      rw [eval_applyCodes]
      by_cases hi : i = 0
      · subst i
        exact Classical.not_not.mp (fun hh => hn.1 ((Behavior.trace_iff_applyList_ne_bot _ _).mpr hh))
      · have hi' : i = 1 := by omega
        subst i
        exact Classical.not_not.mp (fun hh => hn.2 ((Behavior.trace_iff_applyList_ne_bot _ _).mpr hh))
    have hb := (c.applyCodes args).bot_of_all_killed (by decide) hz (fun _ => ⊤)
    rw [eval_applyCodes] at hb
    exact ((Behavior.trace_iff_applyList_ne_bot _ _).mp ha) hb
  · exact sup_le (c.eval_mono (fun _ => _root_.le_top)) (c.eval_mono (fun _ => _root_.le_top))

end HeadExpr

namespace Behavior

/-- Church encoding of the ordered pair of payloads. -/
def topBotPair : Behavior := Algebra.pair ⊤ ⊥
def botTopPair : Behavior := Algebra.pair ⊥ ⊤

private def pairExpr : HeadExpr (Fin 2) :=
  .app (.app (.const (.ofTerm .pair)) (.var 0)) (.var 1)

private theorem pairExpr_eval (env : Fin 2 → Behavior) :
    pairExpr.eval env = Algebra.pair (env 0) (env 1) := by
  change app (app (ofCode (.ofTerm .pair)) (env 0)) (env 1) = _
  rw [← denote_eq]
  rfl

theorem topBotPair_sup_botTopPair : topBotPair ⊔ botTopPair = Algebra.pair ⊤ ⊤ := by
  have h := pairExpr.eval_top_eq_sup_killed
  simp only [pairExpr_eval, HeadExpr.killedEnv, ite_true, ite_false,
    show (1 : Fin 2) ≠ 0 from by decide, show (0 : Fin 2) ≠ 1 from by decide] at h
  exact (sup_comm _ _).trans h.symm

theorem topBotPair_universallyAdditive : UniversallyAdditive topBotPair botTopPair := by
  intro f
  induction f using Quotient.inductionOn with | h f
  have h := (HeadExpr.app (.const f) pairExpr).eval_top_eq_sup_killed
  simp only [HeadExpr.eval, pairExpr_eval, HeadExpr.killedEnv, ite_true, ite_false,
    show (1 : Fin 2) ≠ 0 from by decide, show (0 : Fin 2) ≠ 1 from by decide] at h
  rw [topBotPair_sup_botTopPair]
  exact h.trans (sup_comm _ _)

theorem topBotPair_botTopPair_incomparable :
    ¬ topBotPair ≤ botTopPair ∧ ¬ botTopPair ≤ topBotPair := by
  constructor
  · intro h
    have hh := app_mono h (le_rfl : (Algebra.denote .k : Behavior) ≤ _)
    change app (Algebra.pair ⊤ ⊥) (Algebra.denote .k) ≤
      app (Algebra.pair ⊥ ⊤) (Algebra.denote .k) at hh
    rw [pair_apply, pair_apply, k_apply, k_apply] at hh
    exact top_ne_bot (hh.antisymm _root_.bot_le)
  · intro h
    have hh := app_mono h
      (le_rfl : (app (Algebra.denote .k) (Algebra.denote .identity) : Behavior) ≤ _)
    change app (Algebra.pair ⊥ ⊤) (app (Algebra.denote .k) (Algebra.denote .identity)) ≤
      app (Algebra.pair ⊤ ⊥) (app (Algebra.denote .k) (Algebra.denote .identity)) at hh
    rw [pair_apply, pair_apply, k_apply, k_apply, identity_apply, identity_apply] at hh
    exact top_ne_bot (hh.antisymm _root_.bot_le)

/-- A finite callback that uses its Church-pair input twice. -/
def twoFieldTest : Behavior :=
  Algebra.denote (Expr.close (Expr.abstract
    (.app (.app (.var none) (.const .k))
      (.app (.var none) (.const (.app .k .identity))))))

theorem twoFieldTest_apply (z : Behavior) :
    app twoFieldTest z = app (app z (Algebra.denote .k))
      (app z (app (Algebra.denote .k) (Algebra.denote .identity))) :=
  Algebra.closed_abstract_apply _ z

theorem identity_pair_additivity_counterexample :
    let a : Behavior := Algebra.pair (Algebra.denote .identity) ⊥
    let b : Behavior := Algebra.pair ⊥ (Algebra.denote .identity)
    app twoFieldTest a = ⊥ ∧ app twoFieldTest b = ⊥ ∧
      app twoFieldTest (a ⊔ b) = Algebra.denote .identity ∧
      ¬ UniversallyAdditive a b := by
  dsimp only
  have ha : app twoFieldTest (Algebra.pair (Algebra.denote .identity) ⊥) = ⊥ := by
    rw [twoFieldTest_apply, pair_apply, pair_apply, k_apply, k_apply,
      identity_apply, identity_apply]
  have hb : app twoFieldTest (Algebra.pair ⊥ (Algebra.denote .identity)) = ⊥ := by
    rw [twoFieldTest_apply, pair_apply, pair_apply, k_apply, k_apply,
      identity_apply, bot_apply]
  have hab : app twoFieldTest (Algebra.pair (Algebra.denote .identity) ⊥ ⊔
      Algebra.pair ⊥ (Algebra.denote .identity)) = Algebra.denote .identity := by
    simp only [twoFieldTest_apply, sup_app, pair_apply, k_apply,
      identity_apply, sup_bot_eq, bot_sup_eq]
  refine ⟨ha, hb, hab, ?_⟩
  intro h
  have hh := h twoFieldTest
  rw [ha, hb, hab, sup_idem] at hh
  exact identity_ne_bot hh

end Behavior
end Hstar.Observation
