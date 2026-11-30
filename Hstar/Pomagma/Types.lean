module

public import Hstar.BasicTypes
public import Hstar.Bool
public import Hstar.Box
public import Hstar.Num
public import Hstar.Nuum
public import Hstar.Prod
public import Hstar.Sum
public import Hstar.Unit
import Hstar.Pomagma.Combinators
import Hstar.Polynomial.Composition
import Hstar.AdjointPairs
import Hstar.ConjunctionBounds
import Hstar.Div
import Hstar.StrictPairCompleteness

/-!
# Concrete cast theorems in the source theory's syntax

The constructor and range lemmas use the application heads and disjunction
order of the generated sequents. Definition bridges check the compiled
callbacks extensionally using their application equations.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "P" => (Algebra.denote Term.intersection : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "PAIR" => (Algebra.denote Term.pair : Behavior)
local notation "INL" => (Algebra.denote Term.inl : Behavior)
local notation "INR" => (Algebra.denote Term.inr : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)
local notation "SUBS(" f ", " g ")" => app (app S f) g
local notation "TRAN(" f ", " x ")" => app (app C f) x
local notation "CB" => app C B
local notation "COMP" => Algebra.comp

theorem rawSemi_identity : app rawSemi I = I := by
  rw [rawSemi_eq_semiCandidate, semiCandidate_identity]

theorem rawSemi_bot : app rawSemi BOT = BOT := by
  rw [rawSemi_eq_semiCandidate, semiCandidate_bot]

theorem rawSemi_app_sup (x y : Behavior) :
    app rawSemi (x ⊔ y) = app rawSemi x ⊔ app rawSemi y := by
  rw [rawSemi_eq_semiCandidate]
  exact semiCandidate_preservesJoin x y

theorem rawSuum_bot : app rawSuum BOT = BOT := suumCast.bot

theorem rawProod_bot : app rawProod BOT = BOT := proodCast.bot

theorem rawSuum_inl (x : Behavior) : app rawSuum (inl x) = inl x :=
  (SuumNatural.inl x).fixed

theorem rawSuum_inr (x : Behavior) : app rawSuum (inr x) = inr x :=
  (SuumNatural.inr x).fixed

theorem rawProod_pair_app (x y : Behavior) :
    app rawProod (app (app PAIR x) y) = app (app PAIR x) y :=
  (ProodNatural.pair x y).fixed

theorem prodCast_pair_app (x y : Behavior) :
    app prodCast (app (app PAIR x) y) = app (app PAIR x) y := prodCast_pair x y

theorem prodCast_bot_pair_app : app prodCast BOT = app (app PAIR BOT) BOT := prodCast_bot

theorem unitCast_eq_rawSemi_sup : unitCast = rawSemi ⊔ app J I := by
  rw [rawSemi_eq_semiCandidate]
  apply ext
  intro x
  rw [unitCast_apply, sup_app, j_apply]

theorem numCast_y_succ : app numCast (app Y numSucc) = app Y numSucc := numCast_infinity

theorem nuumCast_y_inr : app nuumCast (app Y INR) = app Y INR := nuumCast_infinity

theorem rawSemi_source_cases (x : Behavior) :
    app rawSemi x = I ∨ app rawSemi x = TOP ∨ x = BOT := by
  rw [rawSemi_eq_semiCandidate]
  have h := semiCandidate_range_rule x
  tauto

theorem rawBoool_cases (x : Behavior) :
    app rawBoool x = falseSelector ∨ app rawBoool x = J ∨ app rawBoool x = K ∨
      app rawBoool x = TOP ∨ x = BOT := by
  have h := rawBoool_range_rule x
  tauto

theorem boolCast_cases (x : Behavior) :
    app boolCast x = falseSelector ∨ app boolCast x = K ∨ app boolCast x = TOP ∨ x = BOT := by
  have h := boolCast_range x
  tauto

theorem maybeCast_cases (x : Behavior) :
    app maybeCast x = inr (app (app (app maybeCast x) TOP) I) ∨
      app maybeCast x = K ∨ app maybeCast x = TOP ∨ x = BOT := by
  have h := maybeCast_range x
  tauto

theorem sumCast_cases (x : Behavior) :
    app sumCast x = inl (app (app (app sumCast x) I) TOP) ∨
      app sumCast x = inr (app (app (app sumCast x) TOP) I) ∨ app sumCast x = TOP ∨ x = BOT := by
  have h := sumCast_range x
  tauto

theorem prodCast_cases (x : Behavior) :
    app prodCast x =
        app (app PAIR (app (app prodCast x) K)) (app (app prodCast x) falseSelector) ∨
      app prodCast x = TOP :=
  (prodCast_range x).symm

theorem numCast_cases (x : Behavior) :
    app numCast x = app numSucc (app numPred x) ∨ app numCast x = K ∨ x = BOT := by
  have h := numCast_range x
  tauto

theorem rawProod_cases (x : Behavior) :
    app rawProod x = TOP ∨ x ≤ app (app PAIR TOP) TOP := by
  by_cases h : x ≤ proodEnvelope
  · exact Or.inr h
  · exact Or.inl (rawProod_raise_of_not_le_envelope h)

theorem boxCast_comp_le (f g : Behavior) (ht : app f TOP ≤ app g TOP)
    (hbox : Algebra.comp f (Algebra.denote .box) ≤ Algebra.comp g (Algebra.denote .box)) :
    Algebra.comp f boxCast ≤ Algebra.comp g boxCast := by
  apply (boxCast_comp_le_iff f g).mpr
  refine ⟨ht, fun a => ?_⟩
  simpa only [comp_apply, box] using app_mono hbox (le_refl a)

theorem prodCast_comp_le (f g : Behavior) (ht : app f TOP ≤ app g TOP)
    (hpair : Algebra.comp (app B f) PAIR ≤ Algebra.comp (app B g) PAIR) :
    Algebra.comp f prodCast ≤ Algebra.comp g prodCast := by
  apply (prodCast_comp_le_iff f g).mpr
  refine ⟨ht, fun a b => ?_⟩
  change app f (app (app PAIR a) b) ≤ app g (app (app PAIR a) b)
  simpa only [comp_apply, b_eval] using app_mono (app_mono hpair (le_refl a)) (le_refl b)

private theorem tran_tran_identity_apply (x y f : Behavior) :
    app TRAN(TRAN(I, x), y) f = app (app f x) y := by
  rw [tran_apply, tran_apply, identity_apply]

theorem numPred_eq_probed_cast :
    numPred = Algebra.comp TRAN(TRAN(I, TOP), I) numCast := by
  apply ext
  intro n
  rw [numPred_apply, comp_apply, tran_tran_identity_apply]

theorem numSucc_eq_guarded_cast :
    numSucc = Algebra.comp (INR ⊔ TRAN(TRAN(I, BOT), BOT)) numCast := by
  apply ext
  intro n
  rw [numSucc_apply, numGuard_apply, comp_apply, sup_app, tran_tran_identity_apply]
  rfl

theorem nuumCast_eq_y :
    nuumCast = app Y (Algebra.comp (app P rawMaaybe)
      (Algebra.comp (app PAIR K) (app B INR))) := by
  change app Y (Algebra.denote .nuumStep) = _
  congr 1
  apply ext
  intro t
  rw [nuumStep_apply, comp_apply, comp_apply, intersection_apply]
  rfl

private theorem numCast_eq_fixed_step (f : Behavior)
    (hf : ∀ t, app f t = numBody numSucc t) : numCast = fixed f := by
  have hupper : fixed f ≤ numCast := by
    apply fixed_le
    rw [hf]
    exact numCast_unfold.ge
  refine hupper.antisymm' ?_
  rw [numCast_eq_fixed]
  apply fixed_le
  rw [numStep_apply]
  have hguard : Algebra.comp numGuard (fixed f) ≤ numSucc :=
    numSucc_eq ▸ Algebra.comp_mono le_rfl hupper
  exact (numBody_mono_left hguard _).trans ((hf _).symm.trans (fixed_unfold f).symm).le

theorem numCast_eq_y :
    numCast = app Y (Algebra.comp (app P maybeCast)
      (Algebra.comp (app C TRAN(I, K)) (app B numSucc))) := by
  rw [leastFixedPoint_apply]
  apply numCast_eq_fixed_step
  intro t
  rw [comp_apply, comp_apply, intersection_apply]
  apply congrArg (intersection maybeCast)
  apply ext
  intro n
  rw [tran_apply, tran_apply, identity_apply, numBranch_apply]
  rfl

theorem rawSemi_eq_abind :
    rawSemi = app aConstructor (COMP (app CB CB) (COMP B B)) := by
  change app aConstructor (Algebra.denote .semiTransport) = _
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  apply ext
  intro f
  simp only [semiTransport_apply, comp_apply, cb_app, b_eval]
  rfl

theorem rawBoox_eq_abind :
    rawBoox = app aConstructor (COMP (app CB (COMP CB B)) (COMP B B)) := by
  change app aConstructor (Algebra.denote .booxTransport) = _
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  apply ext
  intro e
  apply ext
  intro f
  simp only [booxTransport_apply, comp_apply, cb_app, b_eval]
  rfl

theorem rawBoool_eq_abind :
    rawBoool = app aConstructor
      (COMP (app CB SUBS(COMP B (COMP B CB), CB)) (COMP B (COMP B B))) := by
  change app aConstructor (Algebra.denote .booolTransport) = _
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  apply ext
  intro f
  apply ext
  intro x
  apply ext
  intro y
  change app (app (app (booolTransport r s) f) x) y = _
  simp only [booolTransport_apply, comp_apply, cb_app, b_eval, subs_apply]

theorem rawSuum_eq_abind :
    rawSuum = app aConstructor
      (COMP (app CB SUBS(COMP B (COMP B (COMP CB B)), COMP CB B)) (COMP B (COMP B B))) := by
  change app aConstructor (Algebra.denote .suumTransport) = _
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  apply ext
  intro f
  apply ext
  intro x
  apply ext
  intro y
  change app (app (app (suumTransport r s) f) x) y = _
  simp only [suumTransport_apply, comp_apply, cb_app, b_eval, subs_apply]
  rfl

theorem rawMaaybe_eq_abind :
    rawMaaybe = app aConstructor
      (COMP (app CB SUBS(COMP B (COMP B (COMP CB B)), CB)) (COMP B (COMP B B))) := by
  change app aConstructor (Algebra.denote .maaybeTransport) = _
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  apply ext
  intro f
  apply ext
  intro x
  apply ext
  intro y
  change app (app (app (maaybeTransport r s) f) x) y = _
  simp only [maaybeTransport_apply, comp_apply, cb_app, b_eval, subs_apply]
  rfl

private theorem bot_of_b_app_le_maaybe_envelope (x : Behavior)
    (hx : app B x ≤ maaybeEnvelope) : x = BOT := by
  have hs : app x BOT = BOT := by
    have h := app_mono (app_mono hx (le_refl BOT)) (le_refl BOT)
    rw [b_eval, maaybeEnvelope_apply, bot_apply, bot_apply, sup_idem] at h
    exact h.antisymm _root_.bot_le
  by_contra hn
  have ht := app_top_eq_top_of_strict_of_ne_bot x hs hn
  -- These handlers make B x produce TOP and the envelope produce BOT at DIV.
  let p := TRAN(I, BOT)
  let u := COMP div p
  let v := app K p
  have hp (z : Behavior) : app p z = app z BOT := by
    change app TRAN(I, BOT) z = _
    rw [tran_apply, identity_apply]
  have hv (z : Behavior) : app v z = p := k_apply p z
  have hnb : p ≠ BOT := by
    intro he
    have h := congrArg (fun z => app z TOP) he
    rw [hp, top_apply, bot_apply] at h
    exact top_ne_bot h
  have huv : app u v = TOP := by
    change app (COMP div p) v = TOP
    rw [comp_apply, hp, hv, div_eq_top_of_ne_bot hnb]
  have hud : app u div = BOT := by
    change app (COMP div p) div = BOT
    rw [comp_apply, hp, div_bot, div_bot]
  have hvd : app (app v TOP) div = BOT := by
    rw [hv, hp, div_bot]
  have h := app_mono (app_mono (app_mono hx (le_refl u)) (le_refl v)) (le_refl div)
  rw [b_eval, huv, ht, top_apply, maaybeEnvelope_apply, sup_app, hud, hvd, sup_idem] at h
  exact top_ne_bot (h.antisymm _root_.bot_le)

private theorem b_app_bot_eq_bot : app B BOT = BOT := by
  apply ext
  intro y
  apply ext
  intro z
  simp only [b_eval, bot_apply]

/-- Composing the raw MAAYBE cast with B gives DIV. -/
theorem comp_rawMaaybe_b_eq_div : COMP rawMaaybe B = div := by
  apply ext
  intro x
  rw [comp_apply]
  by_cases hx : x = BOT
  · subst x
    rw [b_app_bot_eq_bot]
    exact maaybeCast.bot.trans div_bot.symm
  · rw [rawMaaybe_raise_of_not_le_envelope (mt (bot_of_b_app_le_maaybe_envelope x) hx),
      div_eq_top_of_ne_bot hx]

/-- A strict function above the raw MAAYBE cast also composes with B to DIV. -/
theorem comp_b_eq_div_of_maaybe_le (f : Behavior) (hm : rawMaaybe ≤ f) (hf : f ≤ div) :
    COMP f B = div := by
  apply le_antisymm
  · have hb := (le_div_iff_strict _).mpr b_app_bot_eq_bot
    exact (Algebra.comp_mono hf hb).trans_eq div_is_closure.2
  · exact comp_rawMaaybe_b_eq_div.ge.trans (Algebra.comp_mono hm le_rfl)

theorem rawProod_eq_abind :
    rawProod = app aConstructor (COMP (app CB (COMP CB (COMP B B))) (COMP B B)) := by
  change app aConstructor (Algebra.denote .proodTransport) = _
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  apply ext
  intro p
  apply ext
  intro f
  change app (app (proodTransport r s) p) f = _
  simp only [proodTransport_apply, comp_apply, cb_app, b_eval]

theorem boolCast_eq_p :
    boolCast = app (app P rawBoool)
      SUBS(SUBS(I, TRAN(TRAN(I, K), TOP)), TRAN(TRAN(I, TOP), falseSelector)) := by
  rw [boolCast_eq_intersection, intersection_apply]
  apply congrArg (intersection rawBoool)
  apply ext
  intro x
  simp only [boolDisambiguator_apply, subs_apply, tran_tran_identity_apply, identity_apply]

private theorem rightHandler_apply (p : Behavior) :
    app (COMP (app CB (COMP (app B INR) J)) TRAN(I, TOP)) p = sumRightHandler p := by
  apply ext
  intro a
  simp only [comp_apply, tran_apply, identity_apply, b_eval, sumRightHandler_apply]
  congr 1
  apply ext
  intro b
  simp only [b_eval, j_apply, mergePayload_apply]

theorem maybeCast_eq_p :
    maybeCast = app (app P rawMaaybe)
      SUBS(SUBS(I, TRAN(TRAN(I, K), TOP)), COMP (app CB (COMP (app B INR) J)) TRAN(I, TOP)) := by
  rw [maybeCast_eq_intersection, intersection_apply]
  apply congrArg (intersection rawMaaybe)
  apply ext
  intro p
  simp only [maybeDisambiguator_apply, subs_apply, identity_apply,
    tran_tran_identity_apply, rightHandler_apply]
  apply congrArg (app (app p (app (app p K) TOP)))
  apply ext
  intro a
  rw [maybeHandler_apply, sumRightHandler_apply]
  rfl

private theorem leftHandler_apply (p : Behavior) :
    app TRAN(COMP C (app CB (COMP (app B INL) J)), TOP) p = sumLeftHandler p := by
  apply ext
  intro a
  have hmerge : app (app B INL) (app J a) = mergePayload INL a := by
    apply ext
    intro b
    simp only [b_eval, j_apply, mergePayload_apply]
  simp only [tran_apply, comp_apply, b_eval, sumLeftHandler_apply, hmerge]

theorem sumCast_eq_p :
    sumCast = app (app P rawSuum)
      SUBS(SUBS(I, TRAN(COMP C (app CB (COMP (app B INL) J)), TOP)),
        COMP (app CB (COMP (app B INR) J)) TRAN(I, TOP)) := by
  rw [sumCast_eq_intersection, intersection_apply]
  apply congrArg (intersection rawSuum)
  apply ext
  intro p
  simp only [sumDisambiguator_apply, subs_apply, identity_apply, leftHandler_apply, rightHandler_apply]

theorem rawMaaybe_ci : app rawMaaybe (Algebra.denote .box) = inr TOP :=
  rawMaaybe_continuation

theorem nuumCast_app_sup (x y : Behavior) :
    app nuumCast (x ⊔ y) = app nuumCast x ⊔ app nuumCast y :=
  nuumCast_preservesJoin x y

end Hstar.Observation.Behavior
