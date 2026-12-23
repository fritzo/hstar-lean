module

public import Hstar.KappaDomain.ExtCodes
public import Hstar.KappaDomain.ExtLogic

/-! # Closed universe codes and uniform typed rules -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

structure TarskiUniverseE (K : KappaCard.{u}) where
  /-- The `κ`-separated family of type codes. -/
  codes : Set K.ExtDomain
  /-- `codes` is `κ`-separated. -/
  codes_sep : K.IsKappaSepE codes
  /-- `#codes < κ`. -/
  codes_card : #codes < K.κ
  /-- Decoding each type code to its `κ`-separated carrier. -/
  el : K.ExtDomain → Set K.ExtDomain
  /-- Every decoded carrier is `κ`-separated. -/
  el_sep : ∀ c ∈ codes, K.IsKappaSepE (el c)
  /-- Every decoded carrier has size `< κ`. -/
  el_card : ∀ c ∈ codes, #(el c) < K.κ

namespace TarskiUniverseE

section
variable {K : KappaCard.{u}} (C : Set (Set K.ExtDomain)) (hc : #C < K.κ)
    (hs : ∀ A ∈ C, K.IsKappaSepE A) (hm : ∀ A ∈ C, #A < K.κ)

noncomputable def carrierEmbE : C ↪ K.ExtDomain :=
  let e : C ↪ K.Base := Classical.choice ((Cardinal.le_def C K.Base).mp
    (hc.le.trans_eq K.mk_base.symm))
  e.trans ⟨K.basisE, K.basisE_injective⟩

/-- Assign distinct closed codes to the given carriers. -/
noncomputable def ofCarriersE (hs : ∀ A ∈ C, K.IsKappaSepE A)
    (hm : ∀ A ∈ C, #A < K.κ) : K.TarskiUniverseE where
  codes := Set.range (carrierEmbE C hc)
  codes_sep := IsKappaSepE.mono K.isKappaSepE_basisE (by
    rintro _ ⟨a, rfl⟩
    unfold carrierEmbE
    exact ⟨_, rfl⟩)
  codes_card := mk_range_le.trans_lt hc
  el := Function.extend (carrierEmbE C hc) Subtype.val (fun _ => ∅)
  el_sep := by
    rintro _ ⟨a, rfl⟩
    rw [(carrierEmbE C hc).injective.extend_apply]
    exact hs _ a.property
  el_card := by
    rintro _ ⟨a, rfl⟩
    rw [(carrierEmbE C hc).injective.extend_apply]
    exact hm _ a.property

theorem ofCarriersE_decode (a : C) :
    (ofCarriersE C hc hs hm).el (carrierEmbE C hc a) = a.val :=
  (carrierEmbE C hc).injective.extend_apply Subtype.val (fun _ => ∅) a

theorem ofCarriersE_el_inj {x y : K.ExtDomain}
    (hx : x ∈ (ofCarriersE C hc hs hm).codes) (hy : y ∈ (ofCarriersE C hc hs hm).codes)
    (he : (ofCarriersE C hc hs hm).el x = (ofCarriersE C hc hs hm).el y) : x = y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [ofCarriersE_decode, ofCarriersE_decode] at he
  exact congrArg (carrierEmbE C hc) (Subtype.ext he)

theorem ofCarriersE_el_image :
    (ofCarriersE C hc hs hm).el '' (ofCarriersE C hc hs hm).codes = C := by
  ext a
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [ofCarriersE_decode]
    exact b.property
  · intro ha
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, ofCarriersE_decode C hc hs hm ⟨a, ha⟩⟩

end

/-- Uniform `RESTRICT` combinator over a Tarski universe `U`. -/
noncomputable def uniformRestrict {K : KappaCard.{u}} (U : K.TarskiUniverseE) : K.ExtDomain :=
  K.extFunE U.codes_sep (fun c => by
    classical
    exact if hc : c ∈ U.codes then K.restrictOpE (U.el_sep c hc) else ⊥)

/-- Uniform `FORALL` combinator over a Tarski universe `U`. -/
noncomputable def uniformForall {K : KappaCard.{u}} (U : K.TarskiUniverseE) : K.ExtDomain :=
  K.extFunE U.codes_sep (fun c => K.forallOpE (U.el c))

/-- Uniform `EQ` combinator over a Tarski universe `U`. -/
noncomputable def uniformEq {K : KappaCard.{u}} (U : K.TarskiUniverseE) : K.ExtDomain :=
  K.extFunE U.codes_sep (fun c => by
    classical
    exact if hc : c ∈ U.codes then K.eqOpE (U.el_sep c hc) else ⊥)

/-- Uniform `EPS` combinator over a Tarski universe `U`. -/
noncomputable def uniformEps {K : KappaCard.{u}} (U : K.TarskiUniverseE)
    (default : K.ExtDomain → K.ExtDomain) : K.ExtDomain :=
  K.extFunE U.codes_sep (fun c => K.epsOpE (U.el c) (default c))

theorem app_uniformRestrict {K : KappaCard.{u}} (U : K.TarskiUniverseE)
    {c : K.ExtDomain} (hc : c ∈ U.codes) :
    K.appE U.uniformRestrict c = K.restrictOpE (U.el_sep c hc) := by
  rw [uniformRestrict, K.appE_extFunE U.codes_sep _ hc]
  simp [hc]

theorem app_uniformForall {K : KappaCard.{u}} (U : K.TarskiUniverseE)
    {c : K.ExtDomain} (hc : c ∈ U.codes) :
    K.appE U.uniformForall c = K.forallOpE (U.el c) :=
  K.appE_extFunE U.codes_sep _ hc

theorem app_uniformEq {K : KappaCard.{u}} (U : K.TarskiUniverseE)
    {c : K.ExtDomain} (hc : c ∈ U.codes) :
    K.appE U.uniformEq c = K.eqOpE (U.el_sep c hc) := by
  rw [uniformEq, K.appE_extFunE U.codes_sep _ hc]
  simp [hc]

theorem app_uniformEps {K : KappaCard.{u}} (U : K.TarskiUniverseE)
    (default : K.ExtDomain → K.ExtDomain) {c : K.ExtDomain} (hc : c ∈ U.codes) :
    K.appE (U.uniformEps default) c = K.epsOpE (U.el c) (default c) :=
  K.appE_extFunE U.codes_sep _ hc

variable {K : KappaCard.{u}} (U : K.TarskiUniverseE)

/-- UNIV looks up a type code at a Scott numeral. -/
noncomputable def univOp (level : ℕ → U.codes) : K.ExtDomain :=
  K.extFunE K.isKappaSepE_natSetE fun x =>
    (level (Function.invFun K.scottNatE x)).val

theorem app_univOp (level : ℕ → U.codes) (n : ℕ) :
    K.appE (U.univOp level) (K.scottNatE n) = (level n).val := by
  rw [univOp, K.appE_extFunE _ _ (show K.scottNatE n ∈ K.natSetE from ⟨n, rfl⟩),
    Function.leftInverse_invFun K.scottNatE_injective n]

variable {U} {c : K.ExtDomain} (hc : c ∈ U.codes) {a b p q : K.ExtDomain}
include hc

theorem restrict_apply (ha : a ∈ U.el c) :
    K.appE (K.appE (K.appE U.uniformRestrict c) p) a = K.appE p a := by
  rw [U.app_uniformRestrict hc, K.appE_restrictOpE_mem _ _ ha]

theorem restrict_ext :
    K.appE (K.appE U.uniformRestrict c) p = K.appE (K.appE U.uniformRestrict c) q ↔
      ∀ x ∈ U.el c, K.appE p x = K.appE q x := by
  rw [U.app_uniformRestrict hc, K.restrictOpE_funext]

theorem restrict_idem :
    K.appE (K.appE U.uniformRestrict c) (K.appE (K.appE U.uniformRestrict c) p) =
      K.appE (K.appE U.uniformRestrict c) p := by
  rw [U.app_uniformRestrict hc, K.appE_restrictOpE_idem]

theorem restrict_implication (hp : K.TotalBoolE (U.el c) p) (hq : K.TotalBoolE (U.el c) q) :
    K.composeE K.toSemiE (K.appE (K.appE U.uniformRestrict c) p) ≤
      K.composeE K.toSemiE (K.appE (K.appE U.uniformRestrict c) q) ↔
      ∀ x ∈ U.el c, K.appE p x = K.combK_E → K.appE q x = K.combK_E := by
  rw [U.app_uniformRestrict hc]
  exact K.implicationE_iff _ hp hq

open Classical in
theorem eq_apply (ha : a ∈ U.el c) (hb : b ∈ U.el c) :
    K.appE (K.appE (K.appE U.uniformEq c) a) b = if a = b then K.combK_E else K.combF_E := by
  rw [U.app_uniformEq hc, eqOpE, K.appE_extFunE _ _ ha]
  split
  · subst b
    exact K.appE_chiFunE_mem _ ha rfl
  · rename_i hn
    exact K.appE_chiFunE_not_mem _ hb (fun he => hn (Eq.symm he))

open Classical in
theorem forall_apply (hp : K.TotalBoolE (U.el c) p) :
    K.appE (K.appE U.uniformForall c) p =
      if ∀ x ∈ U.el c, K.appE p x = K.combK_E then K.combK_E else K.combF_E := by
  rw [U.app_uniformForall hc]
  split
  · exact K.appE_forallOpE_true (U.el_card c hc) ‹_›
  · rename_i h
    obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨ha, hn⟩ := not_forall.mp hx
    exact K.appE_forallOpE_false (U.el_card c hc) ha ((hp x ha).resolve_left hn)

variable (d : K.ExtDomain → K.ExtDomain)

theorem eps_witness (hp : K.TotalBoolE (U.el c) p)
    (hex : ∃ x ∈ U.el c, K.appE p x = K.combK_E) :
    K.appE (K.appE (U.uniformEps d) c) p ∈ U.el c ∧
    K.appE p (K.appE (K.appE (U.uniformEps d) c) p) = K.combK_E := by
  obtain ⟨x, hx, he, hw⟩ := K.epsOpE_exists (U.el_card c hc) hp hex
  rw [U.app_uniformEps d hc, hw]
  exact ⟨hx, he⟩

theorem eps_none (hp : ∀ x ∈ U.el c, K.appE p x = K.combF_E) :
    K.appE (K.appE (U.uniformEps d) c) p = d c := by
  rw [U.app_uniformEps d hc, K.epsOpE_none (U.el_card c hc) _ hp]

theorem eps_ext (hp : K.TotalBoolE (U.el c) p)
    (he : ∀ x ∈ U.el c, K.appE p x = K.appE q x) :
    K.appE (K.appE (U.uniformEps d) c) p = K.appE (K.appE (U.uniformEps d) c) q := by
  rw [U.app_uniformEps d hc, K.epsOpE_ext (U.el_card c hc) _ hp he]

variable (R : K.ExtDomain → K.ExtDomain → Prop)

/-- The class is inhabited, so the choice of default is immaterial. -/
theorem quot_eps (ha : a ∈ U.el c) :
    K.appE (K.appE (U.uniformEps d) c)
      (K.chiFunE (U.el_sep c hc) {y | Relation.EqvGen R a y}) =
    K.appE (K.qmkOpE (U.el_sep c hc) R) a := by
  rw [U.app_uniformEps d hc, qmkOpE, K.appE_extFunE _ _ ha]
  obtain ⟨_, _, _, h⟩ := K.quot_choiceE (U.el_card c hc) (U.el_sep c hc) R ha
  rw [h, h]

theorem quot_eq (ha : a ∈ U.el c) (hb : b ∈ U.el c) (h : R a b) :
    K.appE (K.qmkOpE (U.el_sep c hc) R) a = K.appE (K.qmkOpE (U.el_sep c hc) R) b :=
  K.quot_soundE _ R ha hb h

theorem quot_apply (ha : a ∈ U.el c)
    (hp : ∀ x y, R x y → K.appE p x = K.appE p y) :
    K.appE p (K.appE (K.qmkOpE (U.el_sep c hc) R) a) = K.appE p a :=
  K.quot_liftE (U.el_card c hc) _ R (K.appE p) hp ha

end TarskiUniverseE

end Hstar.KappaDomain.KappaCard
