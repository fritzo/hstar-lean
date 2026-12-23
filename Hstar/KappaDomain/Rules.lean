module

public import Hstar.KappaDomain.Types
public import Hstar.KappaDomain.Combinators

/-!
# Rules for uniform operations on type codes

Membership hypotheses are explicit. A level assignment supplies codes for
universes. No assumption that every carrier is coded is needed.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard.TarskiUniverse

universe u

variable {K : KappaCard.{u}} (U : K.TarskiUniverse)

/-- UNIV looks up a type code at a Scott numeral. -/
noncomputable def univOp (level : ℕ → U.codes) : K.Dom :=
  K.extFun K.isKappaSep_natSet fun x =>
    (level (Function.invFun K.scottNat x)).val

theorem app_univOp (level : ℕ → U.codes) (n : ℕ) :
    K.app (U.univOp level) (K.scottNat n) = (level n).val := by
  have hi : Function.Injective K.scottNat := by
    intro i j h
    apply (K.scottNatAtom_mem_iff j i).mp
    rw [h]
    exact (K.scottNatAtom_mem_iff j j).mpr rfl
  rw [univOp, K.app_extFun _ _ (show K.scottNat n ∈ K.natSet from ⟨n, rfl⟩),
    Function.leftInverse_invFun hi n]

variable {U} {c : K.Dom} (hc : c ∈ U.codes) {a b p q : K.Dom}
include hc

theorem restrict_apply (ha : a ∈ U.el c) :
    K.app (K.app (K.app U.uniformRestrict c) p) a = K.app p a := by
  rw [U.app_uniformRestrict hc, K.app_restrictOp_mem _ _ ha]

theorem restrict_ext :
    K.app (K.app U.uniformRestrict c) p = K.app (K.app U.uniformRestrict c) q ↔
      ∀ x ∈ U.el c, K.app p x = K.app q x := by
  rw [U.app_uniformRestrict hc, K.restrictOp_funext]

theorem restrict_idem :
    K.app (K.app U.uniformRestrict c) (K.app (K.app U.uniformRestrict c) p) =
      K.app (K.app U.uniformRestrict c) p := by
  rw [U.app_uniformRestrict hc, K.app_restrictOp_idem]

theorem restrict_implication (hp : K.TotalBool (U.el c) p) (hq : K.TotalBool (U.el c) q) :
    K.compose K.toSemi (K.app (K.app U.uniformRestrict c) p) ⊆
      K.compose K.toSemi (K.app (K.app U.uniformRestrict c) q) ↔
      ∀ x ∈ U.el c, K.app p x = K.combK → K.app q x = K.combK := by
  rw [U.app_uniformRestrict hc, K.app_restrictOp, K.app_restrictOp]
  exact K.implication_iff _ hp hq

open Classical in
theorem eq_apply (ha : a ∈ U.el c) (hb : b ∈ U.el c) :
    K.app (K.app (K.app U.uniformEq c) a) b = if a = b then K.combK else K.combF := by
  rw [U.app_uniformEq hc]
  split
  · subst b
    exact K.app_eqOp_self _ ha
  · exact K.app_eqOp_ne _ ha hb ‹_›

open Classical in
theorem forall_apply (hp : K.TotalBool (U.el c) p) :
    K.app (K.app U.uniformForall c) p =
      if ∀ x ∈ U.el c, K.app p x = K.combK then K.combK else K.combF := by
  rw [U.app_uniformForall hc]
  split
  · exact K.app_forallOp_true (U.el_card c hc) ‹_›
  · rename_i h
    obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨ha, hn⟩ := not_forall.mp hx
    exact K.app_forallOp_false (U.el_card c hc) ha ((hp x ha).resolve_left hn)

variable (d : K.Dom → K.Dom)

theorem eps_witness (hp : K.TotalBool (U.el c) p)
    (hex : ∃ x ∈ U.el c, K.app p x = K.combK) :
    K.app (K.app (U.uniformEps d) c) p ∈ U.el c ∧
    K.app p (K.app (K.app (U.uniformEps d) c) p) = K.combK := by
  obtain ⟨x, hx, he⟩ := hex
  have h : ∃ a : U.el c, K.app p a.val = K.combK := ⟨⟨x, hx⟩, he⟩
  rw [U.app_uniformEps d hc, K.app_epsOp_exists (U.el_card c hc) _ hp h]
  exact ⟨Subtype.property _, WellFounded.min_mem
    (WellOrderingRel.isWellOrder (α := U.el c)).wf _ h⟩

theorem eps_none (hp : ∀ x ∈ U.el c, K.app p x = K.combF) :
    K.app (K.app (U.uniformEps d) c) p = d c := by
  rw [U.app_uniformEps d hc, K.app_epsOp_none (U.el_card c hc) _ hp]

theorem eps_ext (hp : K.TotalBool (U.el c) p)
    (he : ∀ x ∈ U.el c, K.app p x = K.app q x) :
    K.app (K.app (U.uniformEps d) c) p = K.app (K.app (U.uniformEps d) c) q := by
  rw [U.app_uniformEps d hc, K.app_epsOp_ext (U.el_card c hc) _ hp he]

variable (R : K.Dom → K.Dom → Prop)

/-- The class is inhabited, so the choice of default is immaterial. -/
theorem quot_eps (ha : a ∈ U.el c) :
    K.app (K.app (U.uniformEps d) c)
      (K.chiFun (U.el_sep c hc) {y | Relation.EqvGen R a y}) =
    K.app (K.qmkOp (U.el_sep c hc) R) a := by
  rw [U.app_uniformEps d hc, qmkOp, K.app_extFun _ _ ha]
  let f := K.chiFun (U.el_sep c hc) {y | Relation.EqvGen R a y}
  have ht : K.TotalBool (U.el c) f := by
    intro x hx
    by_cases h : Relation.EqvGen R a x
    · exact Or.inl (K.app_chiFun_mem _ hx h)
    · exact Or.inr (K.app_chiFun_not_mem _ hx h)
  have he : ∃ x : U.el c, K.app f x.val = K.combK :=
    ⟨⟨a, ha⟩, K.app_chiFun_mem _ ha (Relation.EqvGen.refl a)⟩
  exact (K.app_epsOp_exists (U.el_card c hc) _ ht he).trans
    (K.app_epsOp_exists (U.el_card c hc) _ ht he).symm

theorem quot_eq (ha : a ∈ U.el c) (hb : b ∈ U.el c) (h : R a b) :
    K.app (K.qmkOp (U.el_sep c hc) R) a = K.app (K.qmkOp (U.el_sep c hc) R) b :=
  K.quot_sound _ (U.el_card c hc) R ha hb h

theorem quot_apply (ha : a ∈ U.el c)
    (hp : ∀ x y, R x y → K.app p x = K.app p y) :
    K.app p (K.app (K.qmkOp (U.el_sep c hc) R) a) = K.app p a :=
  K.quot_lift _ (U.el_card c hc) R (K.app p) hp ha

end Hstar.KappaDomain.KappaCard.TarskiUniverse
