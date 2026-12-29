module

public import Hstar.Oracle.GuardedGeneration
public import Hstar.Oracle.ShallowAlgebra
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Recovering a datatype from its enumeration alone

Run a callback on each enumerated value and pass the result through a selector
at that same value. Comparison of these programs quantifies over the datatype.
A boxed point is in the image of selection exactly when it is a datum.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation

open ClosedLambda Shallow.Basis

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)

/-- Each point admits a selector returning identity there and bottom elsewhere. -/
def Selectable (D : Completion → Prop) :=
  ∀ x, D x → ∃ p, app p x = I ∧ ∀ y, D y → y ≠ x → app p y = BOT

variable {D : Completion → Prop} {e : Completion}

theorem Selectable.isolated (h : Selectable D) : Isolated D := by
  apply isolated_of_singletons
  intro x hx
  obtain ⟨p, hp, hq⟩ := h x hx
  refine ⟨p, fun y hy => ⟨fun he eq => ?_, hq y hy⟩⟩
  subst y
  exact Plotkin.idB_ne_bot (embedding.injective (hp.symm.trans he))

theorem selectable_of_discrete {α : Type} (t : DiscreteTestable α) :
    Selectable (fun x => ∃ a, x = embed (t.encode a)) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨embed (Behavior.app t.eq (t.encode a)), ?_, ?_⟩
  · rw [app_embed, t.eq_encode, ite_eq_left rfl]
  rintro _ ⟨b, rfl⟩ h
  rw [app_embed, t.eq_encode, ite_eq_right (show a ≠ b from fun he => h (he ▸ rfl))]

/-- The finite program sends e, f and p to e (S p f). -/
def selectorBody : Expr (Fin 3) := v2 ⋆ (.const .s ⋆ v0 ⋆ v1)

def selectorTerm : Term := Expr.closeFin selectorBody.bindFin.bindFin.bindFin

def guard (e : Completion) := app (embed (Algebra.denote selectorTerm)) e

theorem guard_apply (e f p : Completion) :
    app (app (guard e) f) p = app e (app (app S p) f) := by
  unfold guard
  approximate_completion
  change Behavior.app (Behavior.app (Behavior.app (lam3 selectorBody) _) _) _ = _
  unfold selectorBody
  beta

/-- Selecting by p yields a consumer of callbacks. -/
def select (e p : Completion) := app (app C (guard e)) p

theorem select_at (he : Enumerates D e) (p f : Completion) :
    app (select e p) f = ⨆ y : {y // D y}, app (app p y.val) (app f y.val) := by
  rw [select, tran_apply, guard_apply, he]
  simp only [subs_apply]

theorem select_point (he : Enumerates D e) (hs : Selectable D) (x : Completion) (hx : D x) :
    ∃ p, select e p = app box x := by
  obtain ⟨p, hp, hq⟩ := hs x hx
  refine ⟨p, ext_app fun f => ?_⟩
  rw [select_at he, box_at]
  refine le_antisymm (iSup_le fun y => ?_) (le_iSup_of_le ⟨x, hx⟩ ?_)
  · by_cases eq : y.val = x
    · rw [eq, hp, identity_apply]
    rw [hq _ y.property eq, bot_apply]
    exact embed_bot_le _
  change app f x ≤ app (app p x) (app f x)
  rw [hp, identity_apply]

/-- All selectors, including nonlinear and ill-behaved ones, preserve the
forward inequality. Only the reverse implication needs point selectors. -/
theorem guard_exact (he : Enumerates D e) (hs : Selectable D) : Guards D (guard e) := by
  intro f g
  constructor
  · intro h x hx
    obtain ⟨p, hp⟩ := select_point he hs x hx
    have ha := congrArg (fun v => app v f) hp
    have hb := congrArg (fun v => app v g) hp
    change app (select e p) f = _ at ha
    change app (select e p) g = _ at hb
    rw [select, tran_apply, box_at] at ha hb
    rw [← ha, ← hb]
    exact app_mono h le_rfl
  intro h
  apply le_of_app_le
  intro p
  rw [guard_apply, guard_apply, he, he]
  exact iSup_mono fun y => by
    rw [subs_apply, subs_apply]
    exact app_mono le_rfl (h _ y.property)

private theorem member_below (he : Enumerates D e) {p x : Completion}
    (hp : select e p = app box x) : ∃ y, D y ∧ y ≤ x := by
  by_contra hn
  have h (y : {y // D y}) : app (annihilator x) y.val = TOP :=
    annihilator_apply_of_not_le (fun le => hn ⟨_, y.property, le⟩)
  have eq : app (select e p) (annihilator x) = app (select e p) TOP := by
    rw [select_at he, select_at he]
    exact iSup_congr fun y => by rw [h y, top_apply]
  rw [hp, box_at, box_at, top_apply, annihilator_apply_of_le le_rfl] at eq
  exact Behavior.bot_ne_top (embedding.injective eq)

/-- If a selected consumer evaluates callbacks at x then x is a datum.
The first test finds a datum y below x. The second isolates y and detects
any extra information in x. -/
theorem select_box_iff (he : Enumerates D e) (hs : Selectable D) (x : Completion) :
    (∃ p, select e p = app box x) ↔ D x := by
  refine ⟨?_, select_point he hs x⟩
  rintro ⟨p, hp⟩
  obtain ⟨y, hy, le⟩ := member_below he hp
  obtain ⟨q, hq, off⟩ := hs y hy
  let f := app (app S q) (annihilator y)
  have zero : app (guard e) f ≤ app (guard e) BOT := by
    apply (guard_exact he hs _ _).mpr
    intro t ht
    unfold f
    rw [subs_apply, bot_apply]
    by_cases eq : t = y
    · rw [eq, hq, identity_apply, annihilator_apply_of_le le_rfl]
    rw [off t ht eq, bot_apply]
  have test : app (select e p) f ≤ app (select e p) BOT := by
    rw [select, tran_apply, tran_apply]
    exact app_mono zero le_rfl
  rw [hp, box_at, box_at, bot_apply] at test
  have hi : I ≤ app q x := hq.ge.trans (app_mono le_rfl le)
  have bound := (app_mono hi (le_refl (app (annihilator y) x)))
  rw [identity_apply, ← subs_apply] at bound
  have eq := le_antisymm (bound.trans test) (embed_bot_le _)
  exact (le_antisymm le (annihilator_apply_eq_bot.mp eq)) ▸ hy

/-- Recovery by the selector equation for every datum already forces
selectability. An output reproducing x cannot come from a larger point.
The callback that vanishes precisely below x proves this even for a
selector that has no prescribed behavior away from the enumeration. -/
theorem selectable_iff (he : Enumerates D e) :
    Selectable D ↔ ∀ x, D x → ∃ p, select e p = app box x := by
  refine ⟨select_point he, fun h => ?_⟩
  have strict (x p : Completion) (hp : select e p = app box x)
      (y : Completion) (hy : D y) (ne : ¬ y ≤ x) : app p y = BOT := by
    have le : app (app p y) (app (annihilator x) y) ≤ app (select e p) (annihilator x) := by
      rw [select_at he]
      exact le_iSup_of_le ⟨y, hy⟩ le_rfl
    rw [hp, box_at, annihilator_apply_of_le le_rfl, annihilator_apply_of_not_le ne] at le
    exact le_antisymm (le_of_app_le fun t =>
      (app_mono le_rfl (le_embed_top t)).trans (le.trans (bot_apply t).ge)) (embed_bot_le _)
  have live (x p : Completion) (hp : select e p = app box x) :
      ∃ y, D y ∧ y ≤ x ∧ app p y ≠ BOT := by
    by_contra hn
    have dead (y : {y // D y}) : app p y.val = BOT := by
      by_cases le : y.val ≤ x
      · exact Classical.byContradiction fun ne => hn ⟨_, y.property, le, ne⟩
      exact strict x p hp _ y.property le
    have le : app (select e p) TOP ≤ BOT := by
      rw [select_at he]
      exact iSup_le fun i => by rw [dead i, bot_apply]
    rw [hp, box_at, top_apply] at le
    exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) le))
  have anti (x y : Completion) (hx : D x) (hy : D y) (le : x ≤ y) : y ≤ x := by
    obtain ⟨p, hp⟩ := h x hx
    obtain ⟨t, _, lt, ht⟩ := live x p hp
    by_contra ne
    exact ht (le_antisymm ((app_mono le_rfl (lt.trans le)).trans_eq (strict x p hp y hy ne))
      (embed_bot_le _))
  intro x hx
  obtain ⟨p, hp⟩ := h x hx
  have off (y : Completion) (hy : D y) (ne : y ≠ x) :=
    strict x p hp y hy fun le => ne (le_antisymm le (anti y x hy hx le))
  refine ⟨p, ext_app fun t => ?_, off⟩
  have eq := select_at he p (app K t)
  rw [hp, box_at, k_apply] at eq
  rw [identity_apply]
  refine le_antisymm (le_trans ?_ eq.ge) (eq.le.trans (iSup_le fun i => ?_))
  · refine le_iSup_of_le ⟨x, hx⟩ ?_
    rw [k_apply]
  rw [k_apply]
  by_cases same : i.val = x
  · rw [same]
  rw [off i.val i.property same, bot_apply]
  exact embed_bot_le _

/-- One existential equality in the shallow language. The input is the
environment, so the bound selector and the input occupy different fields. -/
def member (e : Completion) :=
  concrete.existsS (concrete.eqP (comp (app C (guard e)) concrete.hd) (comp box concrete.tl))

theorem member_decodes (he : Enumerates D e) (hs : Selectable D) (x : Completion) :
    Decodes (app (member e) x) (D x) := by
  rw [← select_box_iff he hs x, member]
  refine decodes_existsS fun p => ?_
  have h := Shallow.decodes_eqP (comp (app C (guard e)) concrete.hd) (comp box concrete.tl) (pair p x)
  rw [comp_apply, comp_apply, hd_pair, tl_pair] at h
  exact h

end Hstar.Observation.Completion.Generation
