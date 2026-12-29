module

public import Hstar.Oracle.FoldBasis
public import Hstar.Oracle.GuardedGeneration
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Soundness of the fold rules on generated carriers

The semantic assumptions are a decoded formula with isolated points, an
exact comparison guard, closure under the two constructors and a program
satisfying the two fold equations. Coverage remains a native order premise.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow.Basis

open Generation

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

variable {D : Completion → Prop} {d g z s r : Completion}

/-- Equations on arbitrary completed inputs, including non-data. -/
structure IsFold (z s r : Completion) : Prop where
  seed : ∀ f h x, app (app (concrete.foldWith r f h) x) z = app f x
  next : ∀ f h x y, app (app (concrete.foldWith r f h) x) (app s y) =
    app (app h (app (app (concrete.foldWith r f h) x) y)) x

theorem bin_at (f x y e : Completion) :
    app (concrete.bin f x y) e = app (app f (app x e)) (app y e) := by
  change app (app (app S (comp f x)) y) e = _
  rw [subs_apply, comp_apply]

theorem valid_of_decode {φ : Completion} {P : Completion → Prop}
    (h : ∀ e, Decodes (app φ e) (P e)) : Valid φ ↔ ∀ e, P e := by
  constructor
  · intro v e
    obtain ⟨Q, hq, q⟩ := v e
    exact (Decodes.unique hq (h e)) ▸ q
  exact fun f e => ⟨_, h e, f e⟩

theorem valid_const_decode {φ : Completion} {P : Prop}
    (h : ∀ e, Decodes (app φ e) P) : Valid φ ↔ P :=
  (valid_of_decode (P := fun _ => P) h).trans ⟨fun hp => hp BOT, fun hp _ => hp⟩

variable (hd : ∀ x, Decodes (app d x) (D x))
include hd

theorem valid_at_value (x : Completion) : Valid (comp d (app K x)) ↔ D x := by
  apply valid_const_decode
  intro e
  rw [comp_apply, k_apply]
  exact hd x

theorem valid_unaryOn (f : Completion) :
    Valid (concrete.unaryOn d f) ↔ ∀ x, D x → D (app f x) := by
  apply valid_const_decode
  intro e
  refine decodes_over hd (P := fun x => D (app f x)) fun x => ?_
  change Decodes (app (comp d (comp f concrete.v0)) (pair x e)) _
  rw [comp_apply, comp_apply, v0_at]
  exact hd _

theorem valid_binaryOn (f : Completion) :
    Valid (concrete.binaryOn d f) ↔ ∀ x, D x → ∀ y, D y → D (app (app f x) y) := by
  apply valid_const_decode
  intro e
  refine decodes_over hd (P := fun x => ∀ y, D y → D (app (app f x) y)) fun x =>
    decodes_over hd (P := fun y => D (app (app f x) y)) fun y => ?_
  change Decodes (app (comp d (concrete.bin f concrete.v1 concrete.v0)) (pair y (pair x e))) _
  rw [comp_apply, bin_at, v0_at, v1_at]
  exact hd _

theorem valid_guarded (hg : Guards D g) (p q : Completion) :
    Valid (concrete.over d (concrete.atom (comp p concrete.hd) (comp q concrete.hd))) ↔
      app g p ≤ app g q := by
  rw [hg]
  apply valid_const_decode
  intro e
  refine decodes_over hd (P := fun x => app p x ≤ app q x) fun x => ?_
  rw [atom_at, comp_apply, comp_apply, hd_pair]
  exact .atom _ _

theorem valid_inductOn (hg : Guards D g) (hz : D z) (hs : ∀ x, D x → D (app s x))
    (hc : Covers g (orbit z s)) : Valid (concrete.inductOn d z s) := by
  intro e
  refine ⟨∀ p, app p z = BOT → (∀ x, D x → app p x = BOT → app p (app s x) = BOT) →
    ∀ x, D x → app p x = BOT, ?_, kernel_induction hg hc hz hs⟩
  rw [inductOn, all_at]
  refine .all fun p => ?_
  rw [Cut.OpenModel.body_at, imp_at, imp_at]
  refine .imp ?_ (.imp ?_ ?_)
  · have h := decodes_mem (app K z) concrete.v0 (pair p e)
    rwa [k_apply, v0_at] at h
  · refine decodes_over hd (P := fun x => app p x = BOT → app p (app s x) = BOT) fun x => ?_
    rw [imp_at]
    have h := decodes_mem concrete.v0 concrete.v1 (pair x (pair p e))
    have h' := decodes_mem (comp s concrete.v0) concrete.v1 (pair x (pair p e))
    rw [v0_at, v1_at] at h
    rw [comp_apply, v0_at, v1_at] at h'
    exact .imp h h'
  refine decodes_over hd (P := fun x => app p x = BOT) fun x => ?_
  have h := decodes_mem concrete.v0 concrete.v1 (pair x (pair p e))
  rwa [v0_at, v1_at] at h

theorem FoldRules.sound (hg : Guards D g) (hi : Isolated D)
    (hz : D z) (hs : ∀ x, D x → D (app s x)) (hr : IsFold z s r) :
    concrete.FoldRules Valid d g z s (orbit z s) r := by
  constructor
  · exact logic_checked
  · exact (form_iff d).mpr fun x => ⟨_, hd x⟩
  · exact fun p q => (valid_guarded hd hg p q).mpr
  · exact fun p q => (valid_guarded hd hg p q).mp
  · exact fun φ h => (comprehension_iff hd).mpr h φ
  · exact valid_inductOn hd hg hz hs
  · intro t ht e
    have back (x : Completion) : app t (app s x) = x := by
      rw [← comp_apply, show comp t s = I from ht, identity_apply]
    refine ⟨∀ x, D x → ∀ y, D y → app s x = app s y → x = y, ?_, fun x _ y _ he => ?_⟩
    · refine decodes_over hd (P := fun x => ∀ y, D y → app s x = app s y → x = y) fun x =>
        decodes_over hd (P := fun y => app s x = app s y → x = y) fun y => ?_
      rw [imp_at]
      have h := decodes_eq (comp s concrete.v1) (comp s concrete.v0) (pair y (pair x e))
      have h' := decodes_eq concrete.v1 concrete.v0 (pair y (pair x e))
      rw [comp_apply, comp_apply, v1_at, v0_at] at h
      rw [v1_at, v0_at] at h'
      exact .imp h h'
    exact (back x).symm.trans ((congrArg (app t) he).trans (back y))
  · intro t hl ht e
    refine ⟨∀ x, D x → app s x ≠ z, ?_, fun x _ he => ?_⟩
    · refine decodes_over hd (P := fun x => app s x ≠ z) fun x => decodes_neg ?_
      have h := decodes_eq (comp s concrete.v0) (app K z) (pair x e)
      rwa [comp_apply, v0_at, k_apply] at h
    have bad : BOT = TOP := by
      rw [← show app t z = BOT from hl, ← he, ← comp_apply,
        show comp t s = app K TOP from ht, k_apply]
    exact Behavior.bot_ne_top (embedding.injective bad)
  · exact fun x e => ⟨_, decodes_eq x x e, rfl⟩
  · intro φ h e
    choose P hp hP using fun x => h (pair x e)
    exact ⟨_, decodes_over hd hp, fun x _ => hP x⟩
  · exact (valid_unaryOn hd I).mpr fun x hx => by rwa [identity_apply]
  · intro x hx
    apply (valid_unaryOn hd (app K x)).mpr
    intro y _
    rw [k_apply]
    exact (valid_at_value hd x).mp hx
  · intro f hf
    apply (valid_binaryOn hd (comp K f)).mpr
    intro x hx y _
    rw [comp_apply, k_apply]
    exact (valid_unaryOn hd f).mp hf x hx
  · intro f h hc hf hh
    apply (valid_binaryOn hd _).mpr
    intro x hx
    apply (covers_iff_induction hg hi hz hs).mp hc
    · rw [hr.seed]
      exact (valid_unaryOn hd f).mp hf x hx
    intro y _ ih
    rw [hr.next]
    exact (valid_binaryOn hd h).mp hh _ ih x hx
  · intro f h
    apply ext_app
    intro e
    change app (concrete.bin _ _ (app K z)) e = app (comp f concrete.v0) e
    rw [bin_at, k_apply, hr.seed, comp_apply]
  · intro f h
    apply ext_app
    intro e
    change app (concrete.bin _ _ (comp s concrete.v0)) e = _
    rw [bin_at, comp_apply, hr.next, bin_at, bin_at]
  · intro x y
    apply ext_app
    intro e
    change app (app (app S (comp K x)) y) e = app x e
    rw [subs_apply, comp_apply, k_apply]

end Hstar.Observation.Completion.Shallow.Basis
