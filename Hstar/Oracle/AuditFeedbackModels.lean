module

public import Hstar.Oracle.AuditFeedback
import Hstar.CombinatorEquations

/-! # Each additional join law is needed for the chosen conversions

Change only the interpretation of the join generator in the algebra
of behaviors. One choice invalidates the right unit. A second preserves
the right unit but invalidates distribution over composition. A third
satisfies both laws and fails pointwise distribution over application.
-/

namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => Term.bottom
local notation "I" => Term.identity
local notation "J" => Term.j
local notation "v(" t ")" => (Algebra.denote t : Behavior)
local infixl:70 " ·· " => Behavior.app

@[instance_reducible] def replaceJoin (u : Behavior) : CombinatoryAlgebra Behavior :=
  { (inferInstance : CombinatoryAlgebra Behavior) with j := u }

local notation "w(" u "," t ")" => (@Algebra.denote Behavior (replaceJoin u) t)

theorem model (u : Behavior) : @Base Behavior (replaceJoin u) := by
  refine @Base.mk Behavior (replaceJoin u) (fun e => Behavior.ext e) ?_
  intro z
  change v(BOT) ·· z = v(BOT)
  rw [Behavior.denote_bottom,Behavior.bot_apply]

theorem at_zero (u : Behavior) (h : u ·· ⊥ ·· ⊥ = ⊥) : w(u,divZero) = ⊥ := by
  let f := v(.b) ·· (u ·· v(BOT)) ·· v(.k)
  have e : w(u,divZero) = v(.leastFixedPoint) ·· f :=
    @Algebra.closed_abstract_apply_two Behavior (replaceJoin u) _ _ _
  rw [e,Behavior.leastFixedPoint_apply]
  apply le_antisymm _ _root_.bot_le
  apply Behavior.fixed_le
  rw [show f ·· ⊥ = u ·· v(BOT) ·· (v(.k) ·· ⊥) from Behavior.b_eval ..,
    Behavior.k_bot,Behavior.denote_bottom,h]

/-- The closed ground calculus with one additional pair. -/
public def Single (f g x y : Term) := x = f ∧ y = g

theorem single_sound {f g x y : Term} (u : Behavior)
    (a : ∀ z, w(u,.top) ·· z = w(u,.top)) (e : w(u,f) = w(u,g))
    (d : Generated (Single f g) x y) : w(u,x) = w(u,y) :=
  @Generated.sound _ _ _ _ (replaceJoin u) (model u) a
    (by rintro _ _ ⟨rfl,rfl⟩; exact e) d

/-- With join interpreted by bottom, pointwise join holds but the
right unit fails already at identity. -/
public theorem unit_needed :
    ¬ Generated (Single composeJoin joinComposites) (Term.identity.join BOT) I := by
  intro d
  have t : w(⊥,.top) = ⊥ :=
    (@Algebra.fixedPoint_apply Behavior (replaceJoin ⊥) ⊥).trans (Behavior.bot_apply _)
  have p : w(⊥,composeJoin) = w(⊥,joinComposites) := by
    apply Behavior.ext
    intro f
    apply Behavior.ext
    intro g
    apply Behavior.ext
    intro u
    refine (@composeJoin_at Behavior (replaceJoin ⊥) f g u).trans
      (Eq.trans ?_ (@joinComposites_at Behavior (replaceJoin ⊥) f g u).symm)
    apply Behavior.ext
    intro t
    change v(.b) ·· ((⊥ : Behavior) ·· f ·· g) ·· u ·· t =
      (⊥ : Behavior) ·· (v(.b) ·· f ·· u) ·· (v(.b) ·· g ·· u) ·· t
    simp only [Behavior.b_eval,Behavior.bot_apply]
  have eq := single_sound ⊥ (by rw [t]; exact Behavior.bot_apply) p d
  have e := congrArg (fun a => a ·· TOP) eq
  change (⊥ : Behavior) ·· v(I) ·· v(BOT) ·· TOP = v(I) ·· TOP at e
  simp only [Behavior.bot_apply,Behavior.identity_apply] at e
  exact Behavior.bot_ne_top e

/-- Enlarge the second input by its value at the greatest behavior. -/
def enlarge : Behavior := v(.s) ·· v(J) ·· (v(.c) ·· v(I) ·· TOP)

def alternative : Behavior := v(.c) ·· (v(.b) ·· v(.b) ·· v(J)) ·· enlarge

theorem apply_alt (x y : Behavior) :
    alternative ·· x ·· y = x ⊔ (y ⊔ y ·· TOP) := by
  rw [alternative,Behavior.tran_apply,Behavior.b_eval,Behavior.b_eval,enlarge,
    Behavior.subs_apply,Behavior.tran_apply,Behavior.identity_apply]
  rfl

theorem top_of_le {u : Behavior} (le : v(J) ≤ u) : w(u,.top) = TOP :=
  le_antisymm (_root_.le_top)
    (Behavior.denote_top.symm.le.trans (Behavior.app_mono (le_refl v(.fixedPoint)) le))

theorem alt_top : w(alternative,.top) = TOP := by
  have le : v(J) ≤ alternative := by
    apply Behavior.le_of_app_le
    intro x
    apply Behavior.le_of_app_le
    intro y
    rw [apply_alt]
    exact sup_le_sup_left le_sup_left _
  exact top_of_le le

theorem alt_unit : w(alternative,Term.c ▹ J ▹ emptyTest) = w(alternative,I) := by
  have z := at_zero alternative (by rw [apply_alt,Behavior.bot_apply,sup_idem,sup_idem])
  apply Behavior.ext
  intro x
  change v(.c) ·· alternative ·· (v(.k) ·· w(alternative,divZero)) ·· x = v(I) ·· x
  rw [Behavior.tran_apply,z,Behavior.k_bot,apply_alt,Behavior.bot_apply,sup_idem,sup_bot_eq,Behavior.identity_apply]

/-- The right unit at the constant DIV BOT does not suffice even for distribution
with the constant bottom program as the environment. -/
public theorem distribution_needed :
    ¬ Generated (Single (Term.c ▹ J ▹ emptyTest) I)
      (Term.bottom.join I ◆ BOT) ((BOT ◆ BOT).join (I ◆ BOT)) := by
  intro d
  have eq := single_sound alternative (by rw [alt_top]; exact Behavior.top_apply) alt_unit d
  have e := congrArg (fun a => a ·· ⊥) eq
  change v(.b) ·· (alternative ·· v(BOT) ·· v(I)) ·· v(BOT) ·· ⊥ =
    alternative ·· (v(.b) ·· v(BOT) ·· v(BOT)) ·· (v(.b) ·· v(I) ·· v(BOT)) ·· ⊥ at e
  have b (f : Behavior) : v(.b) ·· f ·· ⊥ = v(.k) ·· (f ·· ⊥) := by
    apply Behavior.ext
    intro x
    rw [Behavior.b_eval,Behavior.bot_apply,Behavior.k_apply]
  simp only [Behavior.denote_bottom,Behavior.k_apply,b,apply_alt,Behavior.bot_apply,
    Behavior.identity_apply,Behavior.k_bot,sup_top_eq,bot_sup_eq,Behavior.top_apply] at e
  exact Behavior.bot_ne_top e.symm

/-- Apply the alternative operation to the two outputs. -/
def natural := w(alternative,liftedJoin)

theorem natural_at (x y t : Behavior) :
    natural ·· x ·· y ·· t = alternative ·· (x ·· t) ·· (y ·· t) :=
  @liftedJoin_at Behavior (replaceJoin alternative) x y t

theorem natural_top : w(natural,.top) = TOP := by
  have le : v(J) ≤ natural := by
    apply Behavior.le_of_app_le
    intro x
    apply Behavior.le_of_app_le
    intro y
    apply Behavior.le_of_app_le
    intro t
    rw [Behavior.j_apply,Behavior.sup_app,natural_at,apply_alt]
    exact sup_le_sup_left le_sup_left _
  exact top_of_le le

theorem natural_laws {x y} (d : JoinLaw x y) : w(natural,x) = w(natural,y) := by
  refine (@join_iff Behavior (replaceJoin natural) (model natural)).mpr ⟨?_,?_,?_⟩ d
  · intro f g u
    apply Behavior.ext
    intro t
    change v(.b) ·· (natural ·· f ·· g) ·· u ·· t =
      natural ·· (v(.b) ·· f ·· u) ·· (v(.b) ·· g ·· u) ·· t
    simp only [Behavior.b_eval,natural_at]
  · intro f
    apply Behavior.ext
    intro t
    change natural ·· f ·· v(BOT) ·· t = _
    rw [natural_at,apply_alt,Behavior.denote_bottom,Behavior.bot_apply,Behavior.bot_apply,
      sup_idem,sup_bot_eq]
  · have z : natural ·· ⊥ ·· ⊥ = ⊥ := by
      apply Behavior.ext
      intro x
      simp only [natural_at,apply_alt,Behavior.bot_apply,sup_idem]
    apply Behavior.ext
    intro t
    change v(.b) ·· w(natural,.div) ·· v(BOT) ·· t = v(BOT) ·· t
    rw [Behavior.b_eval,Behavior.denote_bottom,Behavior.bot_apply]
    have e := at_zero natural z
    change w(natural,.div) ·· v(BOT) = ⊥ at e
    rwa [Behavior.denote_bottom] at e

/-- Distribution over composition suffices even though it does not
force join to distribute over application in function position. -/
public theorem application_gap :
    let g := Term.k ▹ I
    ¬ Generated JoinLaw (Term.bottom.join g ▹ BOT) ((BOT ▹ BOT).join (g ▹ BOT)) := by
  intro g d
  have e := @Generated.sound _ _ _ _ (replaceJoin natural) (model natural)
    (by rw [natural_top]; exact Behavior.top_apply) (fun k => natural_laws k) d
  have h := congrArg (fun f => f ·· ⊥) e
  change natural ·· v(BOT) ·· (v(.k) ·· v(I)) ·· v(BOT) ·· ⊥ =
    natural ·· (v(BOT) ·· v(BOT)) ·· (v(.k) ·· v(I) ·· v(BOT)) ·· ⊥ at h
  simp only [natural_at,apply_alt,Behavior.k_apply,Behavior.identity_apply,Behavior.bot_apply,
    Behavior.denote_bottom,sup_top_eq,bot_sup_eq,Behavior.top_apply] at h
  exact Behavior.bot_ne_top h.symm

public theorem pointwise_gap : ¬ Generated JoinLaw J liftedJoin := by
  intro h
  let g := Term.k ▹ I
  apply application_gap
  refine .trans (((h.ap (.refl BOT)).ap (.refl g)).ap (.refl BOT)) (.of_open ?_)
  exact liftedJoin_at (Algebra.denote BOT : Open) (Algebra.denote g) (Algebra.denote BOT)

end Hstar.Observation.Completion.Reflection.Audit
