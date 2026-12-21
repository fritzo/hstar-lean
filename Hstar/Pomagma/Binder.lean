module

public import Hstar.A.Leastness -- shake: keep (callback bound and join rule in Pomagma's search)
import Hstar.AdjointPairs
import Hstar.A.Basis
import Hstar.A.Join
import Hstar.A.Reduction
import Hstar.A.Unit
import Hstar.CombinatorEquations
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

/-- Retracting a section applied to four arguments mismatches arity and yields TOP. -/
theorem aConstructor_wb_comp_b_b :
    app A (app (app (Algebra.denote .w) B) (COMP B B)) = TOP := by
  let s : Behavior := COMP K (COMP K (COMP K (Algebra.denote Term.box)))
  let r : Behavior :=
    COMP TRAN(I, I) (COMP TRAN(I, BOT) (COMP TRAN(I, BOT) TRAN(I, BOT))) ⊔
      COMP TRAN(I, BOT) (COMP TRAN(I, BOT) (COMP TRAN(I, BOT)
        TRAN(I, app K (app K (app K (app K TOP))))))
  have hadm : Algebra.Admissible r s := by
    apply Algebra.le_of_app_le
    intro x
    change app (COMP r s) x ≤ app I x
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, k_apply, box_denote_apply,
      bot_apply]
    exact sup_le le_rfl _root_.bot_le
  apply ext; intro x; apply ext; intro y; apply ext; intro z; apply ext; intro w
  simp only [top_apply]
  apply _root_.le_top.antisymm
  have h := aBind_instance_le (app (app (Algebra.denote .w) B) (COMP B B)) [x, y, z, w] hadm
  have hbot : app r (app (app (app (app s BOT) BOT) BOT) BOT) ≤
      app (app (app (app (app A (app (app (Algebra.denote .w) B) (COMP B B))) x) y) z) w := by
    refine le_trans ?_ h
    simp only [applyList, wb_app, comp_apply, b_eval]
    exact app_mono le_rfl (app_mono (app_mono (app_mono (app_mono le_rfl _root_.bot_le)
      _root_.bot_le) _root_.bot_le) _root_.bot_le)
  have htop : TOP ≤ app r (app (app (app (app s BOT) BOT) BOT) BOT) := by
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, k_apply, box_denote_apply]
    exact le_sup_right
  exact htop.trans hbot

/-- Applying `WB r = r ∘ r` to a two-argument section mismatches arity and yields TOP. -/
theorem aConstructor_comp_b_comp_b_wb :
    app A (COMP B (COMP B (app (Algebra.denote .w) B))) = TOP := by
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
  apply ext; intro x; apply ext; intro y
  simp only [top_apply]
  apply _root_.le_top.antisymm
  have h := aBind_instance_le (COMP B (COMP B (app (Algebra.denote .w) B))) [x, y] hadm
  have hbot : app r (app r (app (app s BOT) BOT)) ≤
      app (app (app A (COMP B (COMP B (app (Algebra.denote .w) B)))) x) y := by
    refine le_trans ?_ h
    simp only [applyList, comp_apply, b_eval, wb_app]
    exact app_mono le_rfl (app_mono le_rfl
      (app_mono (app_mono le_rfl _root_.bot_le) _root_.bot_le))
  have h1 : TOP ≤ app r (app (app s BOT) BOT) := by
    simp only [r, s, comp_apply, sup_app, tran_apply, identity_apply, k_apply, box_denote_apply]
    exact le_sup_right
  have h2 : TOP ≤ app r TOP := by
    simp only [r, comp_apply, sup_app, tran_apply, identity_apply, top_apply]
    exact le_sup_left
  exact (h2.trans (app_mono le_rfl h1)).trans hbot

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

private inductive TopSplit : Code → Code → Code → Prop where
  | refl (c : Code) : TopSplit c c c
  | left : TopSplit .top .top .bot
  | right : TopSplit .top .bot .top
  | app {f f1 f2 x x1 x2 : Code} :
      TopSplit f f1 f2 → TopSplit x x1 x2 → TopSplit (.app f x) (.app f1 x1) (.app f2 x2)

private inductive TopSplitList : List Code → List Code → List Code → Prop where
  | nil : TopSplitList [] [] []
  | cons {x x1 x2 : Code} {xs xs1 xs2 : List Code} :
      TopSplit x x1 x2 → TopSplitList xs xs1 xs2 → TopSplitList (x :: xs) (x1 :: xs1) (x2 :: xs2)

private theorem TopSplitList.refl : ∀ xs : List Code, TopSplitList xs xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (TopSplitList.refl xs)

private theorem Succeeds.top_split {t : Code} {args : List Code} (h : Succeeds t args) :
    ∀ {t1 t2 args1 args2}, TopSplit t t1 t2 → TopSplitList args args1 args2 →
      Succeeds t1 args1 ∨ Succeeds t2 args2 := by
  induction h with
  | top args =>
    intro t1 t2 args1 args2 ht _
    cases ht with
    | refl => exact Or.inl (.top _)
    | left => exact Or.inl (.top _)
    | right => exact Or.inr (.top _)
  | app _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with
    | refl => exact (ih (.refl _) (.cons (.refl _) hs)).imp .app .app
    | app hf hx => exact (ih hf (.cons hx hs)).imp .app .app
  | s _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with | refl =>
      cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
        exact (ih (.app (.app hf hx) (.app hg hx)) hs).imp .s .s
  | k _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with | refl =>
      cases hs with | cons hx hs => cases hs with | cons _ hs =>
        exact (ih hx hs).imp .k .k
  | i _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with | refl =>
      cases hs with | cons hx hs =>
        exact (ih hx hs).imp .i .i
  | b _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with | refl =>
      cases hs with | cons hf hs => cases hs with | cons hg hs => cases hs with | cons hx hs =>
        exact (ih (.app hf (.app hg hx)) hs).imp .b .b
  | w _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with | refl =>
      cases hs with | cons hf hs => cases hs with | cons hx hs =>
        exact (ih (.app (.app hf hx) hx) hs).imp .w .w
  | j_left _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with | refl =>
      cases hs with | cons hx hs => cases hs with | cons _ hs =>
        exact (ih hx hs).imp .j_left .j_left
  | j_right _ ih =>
    intro t1 t2 args1 args2 ht hs
    cases ht with | refl =>
      cases hs with | cons _ hs => cases hs with | cons hy hs =>
        exact (ih hy hs).imp .j_right .j_right

/-- Any two TOP arguments split as a join of TOP/BOT and BOT/TOP in H*. -/
theorem app_top_top_eq_sup (f : Behavior) :
    app (app f TOP) TOP = app (app f TOP) BOT ⊔ app (app f BOT) TOP := by
  apply le_antisymm
  · obtain ⟨fc, rfl⟩ := ofCode_surjective f
    change ofCode (.app (.app fc .top) .top) ≤
      ofCode (.app (.app fc .top) .bot) ⊔ ofCode (.app (.app fc .bot) .top)
    have hjoin (a b : Code) : ofCode (.app (.app .j a) b) = ofCode a ⊔ ofCode b := by
      change app (app (Algebra.denote .j : Behavior) (ofCode a)) (ofCode b) = _
      exact j_apply (ofCode a) (ofCode b)
    rw [← hjoin, ofCode_le]
    apply ProbeLess.contextual
    intro args ⟨k, hk⟩
    have hsplit : TopSplit (.app (.app fc .top) .top)
        (.app (.app fc .top) .bot) (.app (.app fc .bot) .top) :=
      .app (.app (.refl fc) .left) .right
    rcases Succeeds.top_split hk hsplit (TopSplitList.refl _) with h1 | h2
    · exact ⟨k, .app (.app (.j_left h1))⟩
    · exact ⟨k, .app (.app (.j_right h2))⟩
  · exact sup_le (app_mono le_rfl _root_.bot_le) (app_mono (app_mono le_rfl _root_.bot_le) le_rfl)

theorem aConstructor_s (f : Behavior) :
    app A (app S f) = app (app f TOP) TOP := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    change app (app (app S f) r) s ≤ _
    rw [subs_apply]
    exact app_mono (app_mono le_rfl _root_.le_top) _root_.le_top
  · rw [app_top_top_eq_sup]
    refine sup_le ?_ ?_
    · have h := aBind_instance_le (app S f) [] safety_generated.admissible
      simpa only [applyList, subs_apply, bot_apply] using h
    · have h := aBind_instance_le (app S f) [] admissible_box_top_k
      have hkt : app K TOP = TOP := by apply ext; intro x; rw [k_apply, top_apply]
      rw [applyList, subs_apply, box_apply, hkt] at h
      exact (app_mono (app_mono le_rfl _root_.bot_le) le_rfl).trans h

theorem aConstructor_comp_s_c (f : Behavior) :
    app A (app (COMP S C) f) = app (app f TOP) TOP := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    change app (app (app (COMP S C) f) r) s ≤ _
    rw [comp_apply, subs_apply, tran_apply]
    exact app_mono (app_mono le_rfl _root_.le_top) _root_.le_top
  · rw [app_top_top_eq_sup]
    refine sup_le ?_ ?_
    · have h := aBind_instance_le (app (COMP S C) f) [] admissible_box_top_k
      have hkt : app K TOP = TOP := by apply ext; intro x; rw [k_apply, top_apply]
      change app (app (app (COMP S C) f) (box TOP)) K ≤ app A (app (COMP S C) f) at h
      have hl : app (app (app (COMP S C) f) (box TOP)) K = app (app f TOP) K := by
        rw [comp_apply, subs_apply, tran_apply, box_apply, hkt]
      rw [hl] at h
      exact (app_mono le_rfl _root_.bot_le).trans h
    · have h := aBind_instance_le (app (COMP S C) f) [] safety_generated.admissible
      simpa only [applyList, comp_apply, subs_apply, tran_apply, bot_apply] using h

private theorem idSec_succ_app (n : Nat) (x y : Behavior) :
    app (app (ASimpleIdentity.idSec (n + 1)) x) y =
      app (ASimpleIdentity.idSec n) (Algebra.pair x y) :=
  ASimple.sectionStep_apply _ _ _

private theorem idSec_apply_k (n : Nat) (x : Behavior) (ys : List Behavior) (hlen : ys.length = n) :
    applyList (applyList (app (ASimpleIdentity.idSec n) x) ys) (List.replicate n K) = x := by
  induction n generalizing x ys with
  | zero =>
    cases ys with
    | nil =>
      change app I x = x
      exact identity_apply x
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ys.length = n := by simpa using hlen
      rw [applyList, idSec_succ_app, List.replicate_succ', applyList_append]
      rw [ih (Algebra.pair x y) ys hlen', applyList, pair_apply, k_apply]
      rfl

private theorem idSec_apply_kill (n : Nat) (x : Behavior) (ys : List Behavior)
    (hlen : ys.length = n + 1) :
    app (applyList (app (ASimpleIdentity.idSec (n + 1)) x) ys) (app K (app K BOT)) = BOT := by
  induction n generalizing x ys with
  | zero =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      cases ys with
      | nil =>
        rw [applyList, applyList, idSec_succ_app]
        change app (app I (Algebra.pair x y)) (app K (app K BOT)) = BOT
        rw [identity_apply, pair_apply, k_apply, k_apply]
      | cons _ _ => simp at hlen
  | succ n ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ys.length = n + 1 := by simpa using hlen
      rw [applyList, idSec_succ_app]
      exact ih (Algebra.pair x y) ys hlen'

private def killArgs (n : Nat) : List Behavior :=
  app K TOP :: List.replicate n (app K (app K BOT)) ++ List.replicate n K

private def killRetract (n : Nat) : Behavior :=
  Hstar.Observation.Behavior.stackMap (killArgs n)

private theorem killRetract_idSec_eq_top (n : Nat) :
    app (killRetract n) (ASimpleIdentity.idSec n) = TOP := by
  rw [killRetract, Hstar.Observation.Behavior.stackMap_apply, killArgs, List.cons_append,
    applyList, applyList_append, idSec_apply_k n (app K TOP) _ List.length_replicate]
  apply ext; intro x; rw [k_apply, top_apply]

private theorem killRetract_idSec_app_eq_bot (n : Nat) (hn : 0 < n) (x : Behavior) :
    app (killRetract n) (app (ASimpleIdentity.idSec n) x) = BOT := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [killRetract, Hstar.Observation.Behavior.stackMap_apply, killArgs]
  have hsplit : (app K TOP :: List.replicate (m + 1) (app K (app K BOT)) ++
      List.replicate (m + 1) K) =
      (app K TOP :: List.replicate m (app K (app K BOT))) ++
        (app K (app K BOT) :: List.replicate (m + 1) K) := by
    simp [List.replicate_succ', List.cons_append, List.append_assoc]
  rw [hsplit, applyList_append]
  have hlen : (app K TOP :: List.replicate m (app K (app K BOT))).length = m + 1 := by simp
  rw [applyList, idSec_apply_kill m x _ hlen, applyList_bot]

/-- Every positive-width basis pair sits below an admissible pair with `r s = TOP`. -/
theorem aConstructor_head_le_iff_app_top (f : Behavior) (xs : List Behavior) (z : Behavior) :
    applyList (app A f) xs ≤ z ↔
      ∀ r s, Algebra.Admissible r s → app r s = TOP → applyList (app (app f r) s) xs ≤ z := by
  constructor
  · intro h r s hadm _
    exact (aConstructor_head_le_iff f xs z).mp h r s hadm
  · intro h
    let topPair (n : {n : Nat // 0 < n}) : Behavior :=
      Algebra.pair (ASimpleIdentity.retract aConstructor n.1 ⊔ killRetract n.1)
        (ASimpleIdentity.idSec n.1)
    have hcov : ∀ args, args ∈ aConstructor.traces →
        ∃ n : {n : Nat // 0 < n}, args ∈ (topPair n).traces := by
      have hpos : Completion.A ≤
          ⨆ n : {n : Nat // 0 < n},
            Completion.embed (Algebra.pair (ASimpleIdentity.retract aConstructor n.1)
              (ASimpleIdentity.idSec n.1)) :=
        ASimpleIdentity.A_le_iSup_pos_widths fun m hm => by
          obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          exact pair_le_aConstructor (widthPair_admissible (m + 1))
      intro args ha
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hpos (Completion.aConstructor_eq_A.le ha)
      exact ⟨n, (traces_le_iff _ _).mpr (pair_mono le_sup_left le_rfl) hn⟩
    apply (traces_le_iff _ _).mp
    intro args ha
    obtain ⟨n, hn⟩ := head_trace_of_cover hcov f xs ha
    rw [pair_apply] at hn
    have hadm : Algebra.Admissible (ASimpleIdentity.retract aConstructor n.1 ⊔ killRetract n.1)
        (ASimpleIdentity.idSec n.1) := by
      apply (Algebra.admissible_iff _ _).mpr
      intro x
      change app (ASimpleIdentity.retract aConstructor n.1 ⊔ killRetract n.1)
        (app (ASimpleIdentity.idSec n.1) x) ≤ x
      rw [sup_app, killRetract_idSec_app_eq_bot n.1 n.2 x, sup_bot_eq]
      exact (Algebra.admissible_iff _ _).mp (widthPair_admissible n.1) x
    have htop : app (ASimpleIdentity.retract aConstructor n.1 ⊔ killRetract n.1)
        (ASimpleIdentity.idSec n.1) = TOP := by
      rw [sup_app, killRetract_idSec_eq_top n.1, sup_top_eq]
    exact (traces_le_iff _ _).mpr (h _ _ hadm htop) hn

theorem aConstructor_subs_cb (f : Behavior) :
    app A (app (app S CB) f) = app (app (app A (Algebra.denote .inr)) f) TOP := by
  have hinr (r s : Behavior) : app (app (app (Algebra.denote .inr : Behavior) r) s) f = app f r :=
    inr_apply r s f
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s hadm
    change app (app (app (app S CB) f) r) s ≤ _
    rw [subs_apply, cb_app, comp_apply]
    have h := aBind_instance_le (Algebra.denote .inr) [f, TOP] hadm
    rw [applyList, applyList, applyList, hinr] at h
    exact (app_mono le_rfl _root_.le_top).trans h
  · apply (aConstructor_head_le_iff_app_top (Algebra.denote .inr) [f, TOP] _).mpr
    intro r s hadm hrs
    rw [applyList, applyList, applyList, hinr]
    have h := aBind_instance_le (app (app S CB) f) [] hadm
    simpa only [applyList, subs_apply, cb_app, comp_apply, hrs] using h

end Hstar.Observation.Behavior
