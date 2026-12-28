module

public import Hstar.Oracle.Residual
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.StrictPairCompleteness
import Hstar.Oracle.CompletedClosure

/-! # Horn characterization of semantic induction by additive tests

Every principal lower set in the completion is the kernel of an additive
test. This lets a first-order rule over tests express leastness without
quantifying over predicates in its premises.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "I" => embed (Algebra.denote Term.identity)

/-- The largest completed test vanishing at the given bound. -/
def annihilator (x : Completion) : Completion :=
  ⨆ h : {h : Completion // app h x = BOT}, h.val

theorem annihilator_apply_of_le {x y : Completion} (hy : y ≤ x) :
    app (annihilator x) y = BOT := by
  rw [annihilator, iSup_app_left]
  exact le_antisymm (iSup_le fun h => (app_mono le_rfl hy).trans_eq h.property)
    (embed_bot_le _)

/-- A single missing trace separates even two nondefinable bounds. -/
theorem annihilator_apply_of_not_le {x y : Completion} (hy : ¬ y ≤ x) :
    app (annihilator x) y = TOP := by
  obtain ⟨args, hargs, hn⟩ := Set.not_subset.mp (show ¬ y.carrier ⊆ x.carrier from hy)
  let f := Algebra.comp Behavior.div (Behavior.stackMap (args.map Behavior.ofCode))
  have hf (b : Behavior) : Behavior.app f b =
      Behavior.app Behavior.div (Behavior.applyList b (args.map Behavior.ofCode)) := by
    unfold f
    rw [Behavior.comp_apply, Behavior.stackMap_apply]
  have hx : app (embed f) x = BOT := by
    rw [app_right]
    refine le_antisymm (iSup_le fun b => ?_) (embed_bot_le _)
    have hz := not_ne_iff.mp (mt (Behavior.trace_iff_applyList_ne_bot b.val args).mpr
      (fun hb => hn (b.property hb)))
    rw [hf, hz, Behavior.div_bot]
  obtain ⟨b, hb, hby⟩ := y.covered hargs
  have ht := embed_app_le (le_iSup (fun h : {h : Completion // app h x = BOT} => h.val)
    ⟨embed f, hx⟩) (show embed b ≤ y from hby)
  rw [hf, Behavior.div_eq_top_of_ne_bot ((Behavior.trace_iff_applyList_ne_bot b args).mp hb)] at ht
  exact le_antisymm (le_embed_top _) ht

theorem annihilator_additive (x : Completion) : Additive (annihilator x) := by
  refine ⟨annihilator_apply_of_le (embed_bot_le _), fun y z => ?_⟩
  refine le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  by_cases hy : y ≤ x
  · by_cases hz : z ≤ x
    · rw [annihilator_apply_of_le (sup_le hy hz)]
      exact embed_bot_le _
    rw [annihilator_apply_of_not_le hz]
    exact (le_embed_top _).trans le_sup_right
  rw [annihilator_apply_of_not_le hy]
  exact (le_embed_top _).trans le_sup_left

theorem annihilator_apply_eq_bot {x y : Completion} :
    app (annihilator x) y = BOT ↔ y ≤ x := by
  refine ⟨fun h => ?_, annihilator_apply_of_le⟩
  by_contra hn
  exact Behavior.bot_ne_top (embedding.injective (h.symm.trans (annihilator_apply_of_not_le hn)))

theorem le_annihilator_iff {h x : Completion} : h ≤ annihilator x ↔ app h x = BOT :=
  ⟨fun he => le_antisymm ((app_mono he le_rfl).trans_eq (annihilator_apply_of_le le_rfl))
    (embed_bot_le _), fun he => le_iSup (fun a : {a : Completion // app a x = BOT} => a.val)
      ⟨h, he⟩⟩

/-- A pair of tests transports failure of a conclusion to failure of
its premises. Only the first test needs to preserve joins. -/
theorem Additive.induction {f g h k : Completion} (hh : Additive h)
    (left : h ≤ comp k f) (right : comp k g ≤ h) :
    app h (covariantSup f g) = BOT := by
  let z := ruleStep Set.univ h BOT
  have bound : covariantSup f g ≤ z := by
    apply sInf_le
    intro y hy
    apply (hh.adjunction y BOT).mp
    calc
      app h y ≤ app k (app f y) := (app_mono left le_rfl).trans_eq (comp_apply _ _ _)
      _ ≤ app k (app g z) := app_mono le_rfl hy
      _ ≤ app h z := (comp_apply _ _ _).ge.trans (app_mono right le_rfl)
      _ ≤ BOT := hh.counit _
  exact le_antisymm ((hh.adjunction _ BOT).mpr bound) (embed_bot_le _)

/-- Every failed bound has one pair of additive tests detecting all
failures at once. The tests can be noncomputable. -/
theorem covariantSup_test_iff (f g x : Completion) :
    x ≤ covariantSup f g ↔
      ∀ h k, Additive h → h ≤ comp k f → comp k g ≤ h → app h x = BOT := by
  constructor
  · intro hx h k hh hl hr
    exact le_antisymm ((app_mono le_rfl hx).trans_eq (hh.induction hl hr)) (embed_bot_le _)
  intro test
  let w := covariantSup f g
  apply annihilator_apply_eq_bot.mp
  refine test (annihilator w) (annihilator (app g w)) (annihilator_additive w) ?_ ?_
  · apply le_of_app_le
    intro y
    rw [comp_apply]
    by_cases hy : app f y ≤ app g w
    · rw [annihilator_apply_of_le (show y ≤ w from covariantSup_closed hy)]
      exact embed_bot_le _
    rw [annihilator_apply_of_not_le hy]
    exact le_embed_top _
  · rw [le_annihilator_iff, comp_apply]
    exact annihilator_apply_of_le le_rfl

/-- Two universal Horn clauses characterize the least solution inside
the completed observation order. The parameters f and g are arbitrary. -/
theorem covariantSup_horn_iff (f g w : Completion) :
    w = covariantSup f g ↔
      (∀ y, app f y ≤ app g w → y ≤ w) ∧
      (∀ h k, Additive h → h ≤ comp k f → comp k g ≤ h → app h w = BOT) := by
  rw [← covariantSup_test_iff]
  exact ⟨by rintro rfl; exact ⟨fun _ => covariantSup_closed, le_rfl⟩,
    fun h => le_antisymm h.2 (sInf_le h.1)⟩

/-- In the accessibility case one test suffices. -/
theorem inductiveSup_test_iff (f x : Completion) :
    x ≤ inductiveSup Set.univ f ↔ ∀ h, Additive h → h ≤ comp h f → app h x = BOT := by
  rw [← covariantSup_identity, covariantSup_test_iff]
  have unit (k) : comp k I = k := ext_app fun y => by rw [comp_apply, identity_apply]
  constructor
  · exact fun test h hh hl => test h h hh hl (unit h).le
  intro test h k hh hl hr
  rw [unit] at hr
  exact test h hh (hl.trans (comp_mono hr le_rfl))

theorem Additive.compose {h k : Completion} (hh : Additive h) (hk : Additive k) :
    Additive (comp h k) := by
  constructor
  · rw [comp_apply, hk.bot, hh.bot]
  intro x y
  rw [comp_apply, hk.join, hh.join, comp_apply, comp_apply]

/-- With additive premises, one test suffices even for a nonlinear
right side. The test observes the premises of the candidate. -/
theorem Additive.test_iff {f : Completion} (hf : Additive f) (g x : Completion) :
    x ≤ covariantSup f g ↔
      ∀ k, Additive k → comp k g ≤ comp k f → app k (app f x) = BOT := by
  constructor
  · intro hx k hk h
    rw [← comp_apply]
    exact (covariantSup_test_iff f g x).mp hx _ k (hk.compose hf) le_rfl h
  intro tests
  rw [hf.reflect, ← annihilator_apply_eq_bot]
  let w := covariantSup f g
  refine tests _ (annihilator_additive _) (le_of_app_le fun y => ?_)
  rw [comp_apply, comp_apply]
  by_cases hy : app f y ≤ app g w
  · have le : y ≤ w := covariantSup_closed hy
    rw [annihilator_apply_of_le (app_mono (le_refl g) le)]
    exact embed_bot_le _
  rw [annihilator_apply_of_not_le hy]
  exact le_embed_top _

/-- Translate conclusions by h and premises by k. The two comparison
squares suffice to transport the whole induction principle. -/
theorem Additive.simulation {f g f' g' h k : Completion} (hh : Additive h)
    (left : comp f' h ≤ comp k f) (right : comp k g ≤ comp g' h) :
    app h (covariantSup f g) ≤ covariantSup f' g' := by
  have assoc (u v w : Completion) : comp (comp u v) w = comp u (comp v w) := by
    apply ext_app
    intro x
    simp only [comp_apply]
  rw [covariantSup_test_iff]
  intro a b ha hl hr
  rw [← comp_apply]
  apply (ha.compose hh).induction (k := comp b k)
  · refine (comp_mono hl le_rfl).trans ?_
    rw [assoc, assoc]
    exact comp_mono le_rfl left
  · rw [assoc]
    refine (comp_mono le_rfl right).trans ?_
    rw [← assoc]
    exact comp_mono hr le_rfl

theorem Additive.iteration {f : Completion} (hf : Additive f) :
    Additive (app V f) := by
  refine ⟨closure_fixed hf.bot.le, fun x y => ?_⟩
  refine le_antisymm (closure_le (sup_le_sup (le_closure _ _) (le_closure _ _)) ?_)
    (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  rw [hf.join]
  exact sup_le_sup (map_closure_le _ _) (map_closure_le _ _)

/-- Adding premises can only shrink the accessible part. -/
theorem inductiveSup_antitone {f g : Completion} (h : f ≤ g) :
    inductiveSup Set.univ g ≤ inductiveSup Set.univ f := by
  apply sInf_le
  intro y hy he
  exact inductiveSup_closed _ _ _ hy ((app_mono h le_rfl).trans he)

/-- Taking any nonempty finite number of steps at once leaves the
accessible part unchanged, even for unbounded branching. -/
theorem Additive.acceleration {f : Completion} (hf : Additive f) :
    inductiveSup Set.univ (comp f (app V f)) = inductiveSup Set.univ f := by
  let p := comp f (app V f)
  have fp : f ≤ p := by
    apply le_of_app_le
    intro x
    unfold p
    rw [comp_apply]
    exact app_mono le_rfl (le_closure _ _)
  let w := inductiveSup Set.univ p
  have step : app f w ≤ w := by
    have hp : Additive p := hf.compose hf.iteration
    exact (app_mono fp le_rfl).trans ((hp.reflect_identity w).mp le_rfl)
  refine le_antisymm (inductiveSup_antitone fp) (sInf_le ?_)
  intro y hy he
  have closed : app f (y ⊔ w) ≤ w := by
    rw [hf.join]
    exact sup_le he step
  apply inductiveSup_closed _ _ _ hy
  change app p y ≤ w
  unfold p
  rw [comp_apply]
  exact (app_mono le_rfl (closure_le le_sup_left (closed.trans le_sup_right))).trans closed

/-- A single target step may be covered by any positive number of source
steps. The finite compositions are expressed by V in the object language. -/
theorem Additive.simulation_closure {f g h : Completion} (hf : Additive f) (hh : Additive h)
    (step : comp g h ≤ comp h (comp f (app V f))) :
    app h (inductiveSup Set.univ f) ≤ inductiveSup Set.univ g := by
  rw [← hf.acceleration, ← covariantSup_identity, ← covariantSup_identity]
  apply hh.simulation step
  apply le_of_app_le
  intro x
  rw [comp_apply, comp_apply, identity_apply, identity_apply]

end Hstar.Observation.Completion
