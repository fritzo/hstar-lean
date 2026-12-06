module

public import Hstar.A.Leastness -- shake: keep (callback bound and join rule in Pomagma's search)
import Hstar.AdjointPairs
import Hstar.A.Basis
import Hstar.A.Join
import Hstar.A.Reduction
import Hstar.Pomagma.Combinators
import Hstar.ConjunctionBounds
import Hstar.StrictPairCompleteness

/-!
# The source ABIND sequents over concrete behaviors

The compiled callbacks are checked by beta equations. The bounds quantify
over one admissible pair per binder using the concrete A trace theorem.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "A" => aConstructor
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "PAIR" => (Algebra.denote Term.pair : Behavior)
local notation "CB" => app C B
local notation "COMP" => Algebra.comp
local notation "TRAN(" f ", " x ")" => app (app C f) x
local notation "SUBS(" f ", " g ")" => app (app S f) g
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

theorem identity_eq_aConstructor_b : I = app A B := by
  symm
  simpa only [identity_apply] using aBind_fusion B I (fun r s => (identity_apply _).symm)

theorem aBind_comp_forward (f : Behavior) :
    app A (app (app B (app B f)) B) = app f I :=
  aBind_fusion _ f (doublePost_apply f B)

theorem aBind_comp_reverse (f : Behavior) :
    app A (Algebra.comp (app B f) CB) = app f TOP := by
  have he (r s : Behavior) :
      app (app (Algebra.comp (app B f) CB) r) s = app f (Algebra.comp s r) := by
    simp only [comp_apply, b_eval, cb_app]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    simpa only [applyList, he] using app_mono (le_refl f)
      (_root_.le_top : Algebra.comp s r ≤ TOP)
  · have h := aBind_instance_le (Algebra.comp (app B f) CB) [] safety_generated.admissible
    have hcomp : Algebra.comp TOP BOT = TOP := by
      apply ext
      intro x
      simp only [comp_apply, top_apply]
    simpa only [applyList, he, hcomp] using h

/-- A can substitute I for the composition of its bound retraction and section. -/
theorem aBind_replace_comp_by_identity (f : Behavior) :
    app A SUBS(COMP S f, B) = app A TRAN(COMP C f, I) := by
  apply aConstructor_eq_of_eq_on_exact_pairs
  intro r s h
  rw [subs_apply, comp_apply, subs_apply, tran_apply, comp_apply, tran_apply]
  change app (app (app f r) s) (COMP r s) = app (app (app f r) s) I
  rw [h]

private theorem exact_pair_retraction_ne_bot {r s : Behavior} (h : COMP r s = I) :
    r ≠ BOT := by
  intro hr
  have ht := congrArg (fun z => app z TOP) h
  rw [comp_apply, identity_apply, hr, bot_apply] at ht
  exact top_ne_bot ht.symm

/-- Under A, applying the retraction to TOP gives TOP in the callback. -/
theorem aBind_exact_retraction_top (f : Behavior) :
    app A SUBS(COMP C f, TRAN(I, TOP)) = app A TRAN(COMP C f, TOP) := by
  apply aConstructor_eq_of_eq_on_exact_pairs
  intro r s h
  have hr := app_top_eq_top_of_strict_of_ne_bot r (admissible_strict h.le)
    (exact_pair_retraction_ne_bot h)
  simp only [subs_apply, comp_apply, tran_apply, identity_apply, hr]

/-- Under A, applying DIV to the retraction gives TOP in the callback. -/
theorem aBind_exact_retraction_div (f : Behavior) :
    app A SUBS(COMP C f, div) = app A TRAN(COMP C f, TOP) := by
  apply aConstructor_eq_of_eq_on_exact_pairs
  intro r s h
  simp only [subs_apply, comp_apply, tran_apply,
    div_eq_top_of_ne_bot (exact_pair_retraction_ne_bot h)]

theorem aBind_retraction (f : Behavior) :
    app A (Algebra.comp K f) = app f div := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s h
    simpa only [applyList, comp_apply, k_apply] using
      app_mono (le_refl f) ((le_div_iff_strict r).mpr (admissible_strict h))
  · simpa only [applyList, comp_apply, k_apply] using
      aBind_instance_le (Algebra.comp K f) [] strictness_generated.admissible

theorem aBind_section (f : Behavior) : app A (app K f) = app f TOP := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    simpa only [applyList, k_apply] using app_mono (le_refl f) (_root_.le_top : s ≤ TOP)
  · simpa only [applyList, k_apply] using aBind_instance_le (app K f) [] safety_generated.admissible

theorem retraction_eq_bot_of_section_top (r : Behavior) (h : Algebra.comp r TOP ≤ I) :
    r = BOT :=
  ((admissible_galois_left_iff safety_galois r).mp h).antisymm _root_.bot_le

theorem retraction_le_box_top_of_section_k (r : Behavior) (h : Algebra.comp r K ≤ I) :
    r ≤ box TOP := by
  have hlower : lower = box TOP := by
    apply ext
    intro x
    rw [lower_apply, box_apply]
  rw [← hlower]
  exact (admissible_galois_left_iff lower_raise_galois r).mp h

theorem tran_tran_identity_le_aConstructor (r s : Behavior) (h : Algebra.comp r s ≤ I) :
    TRAN(TRAN(I, r), s) ≤ A := by
  have he : TRAN(TRAN(I, r), s) = Algebra.pair r s := by
    apply ext
    intro f
    rw [tran_apply, tran_apply, identity_apply]
    exact (Algebra.pair_apply r s f).symm
  rw [he]
  exact pair_le_aConstructor h

theorem aBind_postcomposition (f : Behavior) :
    app A (Algebra.comp (app CB B) (Algebra.comp f B)) ≤ app A f := by
  apply (aConstructor_head_le_iff _ [] _).mpr
  intro r s h
  have hp : Algebra.Admissible (app B r) (app B s) := Algebra.admissible_post h
  simpa only [applyList, comp_apply, cb_app, b_eval] using
    aBind_instance_le f [] hp

theorem aBind_precomposition (f : Behavior) :
    app A (Algebra.comp (app C (Algebra.comp f CB)) CB) ≤ app A f := by
  apply (aConstructor_head_le_iff _ [] _).mpr
  intro r s h
  have hp : Algebra.Admissible (app CB s) (app CB r) := Algebra.admissible_pre h
  simpa only [applyList, comp_apply, tran_apply] using
    aBind_instance_le f [] hp

theorem aBind_app (f x : Behavior) :
    app (app A f) x = app A TRAN(Algebra.comp C f, x) := by
  apply aBind_head
  intro r s
  simp only [tran_apply, comp_apply]

private theorem aBind_spine (f k : Behavior) (xs ys : List Behavior)
    (hk : ∀ r s, applyList (app (app f r) s) xs = applyList (app (app k r) s) ys) :
    applyList (app A f) xs = applyList (app A k) ys := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff f xs _).mpr
    intro r s h
    rw [hk]
    exact aBind_instance_le k ys h
  · apply (aConstructor_head_le_iff k ys _).mpr
    intro r s h
    rw [← hk]
    exact aBind_instance_le f xs h

theorem aBind_comp_left (f g : Behavior) :
    Algebra.comp (app A f) g = app A (Algebra.comp (app B (app CB g)) f) := by
  apply ext
  intro x
  rw [comp_apply]
  refine aBind_spine f _ [app g x] [x] ?_
  intro r s
  simp only [applyList, comp_apply, b_eval, cb_app]

theorem aBind_tran_left (f g : Behavior) :
    TRAN(app A f, g) = app A TRAN(Algebra.comp C (Algebra.comp (app B C) f), g) := by
  apply ext
  intro x
  rw [tran_apply]
  refine aBind_spine f _ [x, g] [x] ?_
  intro r s
  simp only [applyList, tran_apply, comp_apply, b_eval]

theorem aBind_subs_left (f g : Behavior) :
    SUBS(app A f, g) = app A TRAN(Algebra.comp C (Algebra.comp (app B S) f), g) := by
  apply ext
  intro x
  rw [subs_apply]
  refine aBind_spine f _ [x, app g x] [x] ?_
  intro r s
  simp only [applyList, tran_apply, comp_apply, b_eval, subs_apply]

/-- An arbitrary definable argument context preserves the bound on each
instance. Equality requires more than monotonicity of the context. -/
theorem aBind_argument_le (f g : Behavior) :
    app A (Algebra.comp (app B g) f) ≤ app g (app A f) := by
  apply (aConstructor_head_le_iff _ [] _).mpr
  intro r s h
  simpa only [applyList, comp_apply, b_eval] using app_mono (le_refl g) (aBind_instance_le f [] h)

theorem aBind_comp_right (f g : Behavior) :
    app A (Algebra.comp (app B (app B g)) f) ≤ Algebra.comp g (app A f) :=
  aBind_argument_le f (app B g)

theorem aBind_tran_right (f g : Behavior) :
    app A (Algebra.comp (app B (app C g)) f) ≤ TRAN(g, app A f) :=
  aBind_argument_le f (app C g)

theorem aBind_subs_right (f g : Behavior) :
    app A (Algebra.comp (app B (app S g)) f) ≤ SUBS(g, app A f) :=
  aBind_argument_le f (app S g)

theorem aBind_sup_right (f x : Behavior) :
    app A f ⊔ x = app A (Algebra.comp (app B (app J x)) f) := by
  have hj : PreservesJoin (app J x) := by
    intro a b
    simpa only [j_apply, sup_idem] using (sup_sup_sup_comm x x a b)
  simpa only [j_apply, sup_comm] using
    aBind_preservesJoin_comm f (app J x) (Algebra.comp (app B (app J x)) f) hj
      (doublePost_apply (app J x) f)

private def composePairCallback (f : Behavior) : Behavior :=
  Algebra.comp (app CB (Algebra.comp CB CB)) (Algebra.comp CB (Algebra.comp (app B f) B))

private theorem composePairCallback_apply (f r s t u : Behavior) :
    app (app (app (app (composePairCallback f) r) s) t) u =
      app (app f (Algebra.comp r t)) (Algebra.comp u s) := by
  simp only [composePairCallback, comp_apply, cb_app, b_eval]
  rfl

theorem aBind_pair_composition (f : Behavior) :
    app A (Algebra.comp (app B A)
      (Algebra.comp (app CB (Algebra.comp CB CB)) (Algebra.comp CB (Algebra.comp (app B f) B)))) =
      app A f := by
  change app A (Algebra.comp (app B A) (composePairCallback f)) = _
  have houter (r s : Behavior) :
      app (app (Algebra.comp (app B A) (composePairCallback f)) r) s =
        app A (app (app (composePairCallback f) r) s) := by
    rw [comp_apply, b_eval]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s hrs
    simp only [applyList, houter]
    apply (aConstructor_head_le_iff _ [] _).mpr
    intro t u htu
    simpa only [applyList, composePairCallback_apply] using
      aBind_instance_le f [] (Algebra.admissible_comp hrs htu)
  · apply (aConstructor_head_le_iff f [] _).mpr
    intro r s hrs
    have hinner := aBind_instance_le (app (app (composePairCallback f) r) s) []
      Algebra.admissible_identity
    have hb := aBind_instance_le (Algebra.comp (app B A) (composePairCallback f)) [] hrs
    simp only [applyList, houter] at hb
    simpa only [applyList, composePairCallback_apply, Algebra.comp_identity,
      Algebra.identity_comp] using hinner.trans hb

section

local notation "compiledCheck" => COMP (app B (app CB K))
  (COMP (app B C) (COMP (app CB (app CB TRAN(I, BOT))) B))
local notation "compiledProbe" => TRAN(COMP C (app CB TRAN(I, TOP)), K)
local notation "pairSection" => app CB (COMP (app CB PAIR) B)
local notation "compiledWiden" => COMP (app B pairSection)
  (COMP (app B PAIR) (COMP (app J compiledProbe) (COMP (app CB compiledCheck) B)))
local notation "identityPair" => app (app PAIR I) I

private theorem compiledCheck_eq : compiledCheck = (Algebra.denote ASimple.checkTerm : Behavior) := by
  apply ext
  intro r
  apply ext
  intro u
  apply ext
  intro r'
  apply ext
  intro s'
  simp only [comp_apply, b_eval, tran_apply, identity_apply, ASimple.check_apply]

private theorem compiledWiden_eq :
    compiledWiden = (Algebra.denote ASimple.widenTerm : Behavior) := by
  apply ext
  intro a
  apply ext
  intro r
  apply ext
  intro s
  rw [ASimple.widen_apply]
  have hr : app compiledProbe r ⊔ app (COMP (app B a) compiledCheck) r =
      app (app (Algebra.denote ASimple.retractStepTerm) a) r := by
    apply ext
    intro u
    simp only [sup_app, comp_apply, b_eval, tran_apply, identity_apply, ASimple.retractStep_apply]
    rw [← compiledCheck_eq]
    simp only [comp_apply, b_eval, tran_apply]
  have hs : COMP (app B s) PAIR = app (Algebra.denote ASimple.sectionStep) s := by
    apply ext
    intro x
    apply ext
    intro y
    rw [comp_apply, b_eval, ASimple.sectionStep_apply]
    rfl
  simp only [comp_apply, b_eval, cb_app, j_apply, sup_app]
  simp only [comp_apply, cb_app] at hr
  rw [hr, hs]
  rfl

theorem aConstructor_eq_source_fix :
    A = app Y (COMP (app J identityPair) SUBS(I, compiledWiden)) := by
  rw [leastFixedPoint_apply]
  conv_lhs => rw [aConstructor_eq_fixed]
  congr 1
  apply ext
  intro a
  rw [ASimpleIdentity.operator_apply]
  simp only [comp_apply, subs_apply, j_apply, identity_apply, compiledWiden_eq]
  rfl

theorem aConstructor_source_unfold :
    identityPair ⊔ app A
      (COMP pairSection (COMP PAIR (compiledProbe ⊔ COMP (app B A) compiledCheck))) = A := by
  have he : COMP pairSection (COMP PAIR (compiledProbe ⊔ COMP (app B A) compiledCheck)) =
      app compiledWiden A := by
    apply ext
    intro r
    apply ext
    intro s
    simp only [comp_apply, b_eval, cb_app, j_apply, sup_app]
  rw [he, compiledWiden_eq]
  have h := (fixed_unfold ASimpleIdentity.operator).symm
  rw [← aConstructor_eq_fixed, ASimpleIdentity.operator_apply] at h
  exact h

end

private theorem box_denote_apply (x f : Behavior) :
    app (app (Algebra.denote Term.box) x) f = app f x := box_apply x f

/-- Retracting a section applied to two arguments mismatches arity and yields TOP. -/
theorem aConstructor_comp_b_b : app A (COMP B B) = TOP := by
  let s : Behavior := COMP K (Algebra.denote Term.box)
  let r : Behavior :=
    COMP TRAN(I, I) TRAN(I, BOT) ⊔ COMP TRAN(I, BOT) TRAN(I, app K (app K TOP))
  have hadm : Algebra.Admissible r s := by
    apply Algebra.le_of_app_le
    intro x
    change app (COMP r s) x ≤ app I x
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, k_apply, box_denote_apply,
      bot_apply]
    exact sup_le le_rfl _root_.bot_le
  apply ext
  intro x
  apply ext
  intro y
  simp only [top_apply]
  apply _root_.le_top.antisymm
  have h := aBind_instance_le (COMP B B) [x, y] hadm
  have hbot : app r (app (app s BOT) BOT) ≤ app (app (app A (COMP B B)) x) y := by
    refine le_trans ?_ h
    simp only [applyList, comp_apply, b_eval]
    exact app_mono le_rfl (app_mono (app_mono le_rfl _root_.bot_le) _root_.bot_le)
  have htop : TOP ≤ app r (app (app s BOT) BOT) := by
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, k_apply, box_denote_apply]
    exact le_sup_right
  exact htop.trans hbot

/-- Retracting a section applied to three arguments mismatches arity and yields TOP. -/
theorem aConstructor_comp_b_comp_b_b : app A (COMP B (COMP B B)) = TOP := by
  let s : Behavior := COMP K (COMP K (Algebra.denote Term.box))
  let r : Behavior :=
    COMP TRAN(I, I) (COMP TRAN(I, BOT) TRAN(I, BOT)) ⊔
      COMP TRAN(I, BOT) (COMP TRAN(I, BOT) TRAN(I, app K (app K (app K TOP))))
  have hadm : Algebra.Admissible r s := by
    apply Algebra.le_of_app_le
    intro x
    change app (COMP r s) x ≤ app I x
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, k_apply, box_denote_apply,
      bot_apply]
    exact sup_le le_rfl _root_.bot_le
  apply ext
  intro x
  apply ext
  intro y
  apply ext
  intro z
  simp only [top_apply]
  apply _root_.le_top.antisymm
  have h := aBind_instance_le (COMP B (COMP B B)) [x, y, z] hadm
  have hbot : app r (app (app (app s BOT) BOT) BOT) ≤
      app (app (app (app A (COMP B (COMP B B))) x) y) z := by
    refine le_trans ?_ h
    simp only [applyList, comp_apply, b_eval]
    exact app_mono le_rfl
      (app_mono (app_mono (app_mono le_rfl _root_.bot_le) _root_.bot_le) _root_.bot_le)
  have htop : TOP ≤ app r (app (app (app s BOT) BOT) BOT) := by
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, k_apply, box_denote_apply]
    exact le_sup_right
  exact htop.trans hbot

/-- Retracting a precomposed section `s o x` mismatches arity and yields TOP. -/
theorem comp_aConstructor_comp_cb_cb : COMP A (COMP CB CB) = TOP := by
  let s : Behavior := Algebra.denote Term.box
  let r : Behavior := TRAN(I, I) ⊔ COMP TRAN(I, app K TOP) TRAN(I, BOT)
  have hadm : Algebra.Admissible r s := by
    apply Algebra.le_of_app_le
    intro x
    change app (COMP r s) x ≤ app I x
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, box_denote_apply, bot_apply]
    exact sup_le le_rfl _root_.bot_le
  apply ext
  intro x
  rw [comp_apply, top_apply]
  apply _root_.le_top.antisymm
  have h := aBind_instance_le (app (COMP CB CB) x) [] hadm
  have hbot : app r (COMP s BOT) ≤ app A (app (COMP CB CB) x) := by
    refine le_trans ?_ h
    simp only [applyList, comp_apply, cb_app]
    exact app_mono le_rfl (Algebra.comp_mono le_rfl _root_.bot_le)
  have htop : TOP ≤ app r (COMP s BOT) := by
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, box_denote_apply, k_apply,
      bot_apply]
    exact le_sup_right
  exact htop.trans hbot

/-- `A ∘ K` applies its argument to TOP, the greatest admissible section. -/
theorem comp_aConstructor_k : Algebra.comp A K = box TOP := by
  apply ext
  intro f
  rw [comp_apply, box_apply]
  exact aBind_section f

private theorem admissible_box_top_k : Algebra.Admissible (box TOP) K := by
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.comp (box TOP) K) x ≤ app I x
  rw [comp_apply, box_apply, k_apply, identity_apply]

/-- Applying `A` to `WB = λr s. r (r s)` yields TOP, witnessed by `(CI TOP, K)`. -/
theorem aConstructor_wb : app A (app (Algebra.denote .w) B) = TOP := by
  apply _root_.le_top.antisymm
  have h := aBind_instance_le (app (Algebra.denote .w) B) [] admissible_box_top_k
  have hw : app (app (app (Algebra.denote .w) B) (box TOP)) K = TOP := by
    have h1 : app (app (Algebra.denote .w) B) (box TOP) = app (app B (box TOP)) (box TOP) :=
      Algebra.w_apply B (box TOP)
    rw [h1, b_eval, box_apply, box_apply, k_apply]
  simpa only [applyList, hw] using h

/-- `A ∘ B` applies its argument to TOP, witnessed by `(CI TOP, K)` since `K TOP = TOP`. -/
theorem comp_aConstructor_b : Algebra.comp A B = box TOP := by
  apply ext
  intro f
  rw [comp_apply, box_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    simpa only [applyList, b_eval] using app_mono le_rfl (_root_.le_top : app r s ≤ TOP)
  · have h := aBind_instance_le (app B f) [] admissible_box_top_k
    have hkt : app K TOP = TOP := by
      apply ext; intro x; rw [k_apply, top_apply]
    simpa only [applyList, b_eval, box_apply, hkt] using h

end Hstar.Observation.Behavior
