module

public import Hstar.KappaDomain.ExtSeparated
public import Hstar.KappaDomain.Types

/-! # Restricted dependent functions on the extensional domain -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

variable (K : KappaCard.{u}) {A : Set K.ExtDomain} (hA : K.IsKappaSepE A)

noncomputable def restrictOpE := K.toExt (K.restrictOp hA)

theorem appE_restrictOpE (f : K.ExtDomain) :
    K.appE (K.restrictOpE hA) f = K.toExt (K.app (K.restrictOp hA) f.val) :=
  K.appE_toExt _ f

theorem appE_restrictOpE_mem (f : K.ExtDomain) {a : K.ExtDomain} (ha : a ∈ A) :
    K.appE (K.appE (K.restrictOpE hA) f) a = K.appE f a := by
  rw [K.appE_restrictOpE, K.appE_toExt, K.app_restrictOp_mem hA _ ⟨a, ha, rfl⟩]
  exact K.toExt_val (K.appE f a)

lemma extFun_congr {B : Set K.Dom} (h : K.IsKappaSep B) {f g : K.Dom → K.Dom}
    (he : ∀ x ∈ B, f x = g x) : K.extFun h f = K.extFun h g := by
  unfold extFun
  congr 1
  funext x
  congr 1
  funext b
  rw [he _ b.property]

theorem extFunE_eq_restrict (g : K.ExtDomain → K.ExtDomain) (f : K.ExtDomain)
    (he : ∀ x ∈ A, g x = K.appE f x) :
    K.extFunE hA g = K.appE (K.restrictOpE hA) f := by
  rw [extFunE, K.appE_restrictOpE, K.app_restrictOp]
  apply congrArg K.toExt
  apply K.extFun_congr
  rintro _ ⟨a, ha, rfl⟩
  rw [K.toExt_val, he a ha]
  rfl

theorem restrictOpE_funext (f g : K.ExtDomain) :
    K.appE (K.restrictOpE hA) f = K.appE (K.restrictOpE hA) g ↔
      ∀ a ∈ A, K.appE f a = K.appE g a := by
  constructor
  · intro h a ha
    rw [← K.appE_restrictOpE_mem hA f ha, h, K.appE_restrictOpE_mem hA g ha]
  · intro h
    rw [← K.extFunE_eq_restrict hA (K.appE f) f (fun _ _ => rfl)]
    exact K.extFunE_eq_restrict hA _ g h

theorem appE_restrictOpE_idem (f : K.ExtDomain) :
    K.appE (K.restrictOpE hA) (K.appE (K.restrictOpE hA) f) = K.appE (K.restrictOpE hA) f :=
  (K.restrictOpE_funext hA _ _).mpr fun _ ha => K.appE_restrictOpE_mem hA f ha

def piSetE (B : K.ExtDomain → Set K.ExtDomain) : Set K.ExtDomain :=
  {g | ∃ f, (∀ a ∈ A, K.appE f a ∈ B a) ∧ g = K.appE (K.restrictOpE hA) f}

lemma isKappaSepE_empty : K.IsKappaSepE ∅ := by
  apply sepE_of_detect
  simp

theorem piSetE_empty (B : K.ExtDomain → Set K.ExtDomain) :
    K.piSetE K.isKappaSepE_empty B = {⊥} := by
  have h (f : K.ExtDomain) : K.appE (K.restrictOpE K.isKappaSepE_empty) f = ⊥ := by
    rw [K.appE_restrictOpE, K.app_restrictOp]
    have he : K.extFun K.isKappaSepE_empty (K.app f.val) = ∅ := by
      ext b
      simp [extFun, lam, underlying]
    rw [he, K.toExt_bot]
  ext x
  constructor
  · rintro ⟨f, _, rfl⟩
    exact h f
  · rintro rfl
    exact ⟨⊥, fun _ ha => ha.elim, (h _).symm⟩

theorem isKappaSepE_piSetE (hc : #A < K.κ) {B : K.ExtDomain → Set K.ExtDomain}
    (hb : ∀ a ∈ A, K.IsKappaSepE (B a)) : K.IsKappaSepE (K.piSetE hA B) := by
  apply sepE_of_detect
  rintro _ ⟨f, hf, rfl⟩
  have ht (a : A) := ((hb _ a.property).detect (hf _ a.property)).pull
    (K.contE_left a.val) (K.appE_restrictOpE_mem hA f a.property)
  refine (detectE_all hc ht).imp ?_
  rintro _ h ⟨g, hg, rfl⟩
  apply (K.restrictOpE_funext hA g f).mpr
  intro a ha
  have he := h ⟨a, ha⟩
  simp only [K.appE_restrictOpE_mem hA g ha] at he
  exact he (hg a ha)

theorem card_piSetE (hc : #A < K.κ) {B : K.ExtDomain → Set K.ExtDomain}
    (hb : ∀ a ∈ A, #(B a) < K.κ) : #(K.piSetE hA B) < K.κ := by
  let F := fun x => K.underlying (B (K.toExt x))
  have hs : K.piSetE hA B ⊆ K.toExt '' K.piSet hA F := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨_, ⟨f.val, ?_, rfl⟩, (K.appE_restrictOpE hA f).symm⟩
    rintro _ ⟨a, ha, rfl⟩
    unfold F
    rw [K.toExt_val]
    exact ⟨_, hf a ha, rfl⟩
  refine ((mk_le_mk_of_subset hs).trans mk_image_le).trans_lt
    (K.card_piSet hA (mk_image_le.trans_lt hc) ?_)
  rintro _ ⟨a, ha, rfl⟩
  unfold F
  rw [K.toExt_val]
  exact mk_image_le.trans_lt (hb a ha)

theorem card_boolSetE : #(K.boolSetE) < K.κ := by
  have he : K.boolSetE = K.toExt '' K.boolSet := by
    simp [boolSetE, boolSet, combK_E, combF_E]
  rw [he]
  exact mk_image_le.trans_lt K.card_boolSet

def chiFamilyE : Set K.ExtDomain := {p | ∃ S ⊆ A, p = K.chiFunE hA S}

theorem chiFamilyE_subset_piSetE : K.chiFamilyE hA ⊆ K.piSetE hA (fun _ => K.boolSetE) := by
  rintro _ ⟨S, _, rfl⟩
  refine ⟨K.chiFunE hA S, fun a ha => ?_, ?_⟩
  · by_cases h : a ∈ S
    · rw [K.appE_chiFunE_mem hA ha h]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rw [K.appE_chiFunE_not_mem hA ha h]
      exact Set.mem_insert _ _
  · unfold chiFunE
    apply K.extFunE_eq_restrict
    intro a ha
    rw [K.appE_extFunE hA _ ha]

theorem isKappaSepE_chiFamilyE (hc : #A < K.κ) : K.IsKappaSepE (K.chiFamilyE hA) :=
  IsKappaSepE.mono (K.isKappaSepE_piSetE hA hc (fun _ _ => K.isKappaSepE_boolSetE))
    (K.chiFamilyE_subset_piSetE hA)

theorem card_chiFamilyE (hc : #A < K.κ) : #(K.chiFamilyE hA) < K.κ :=
  (mk_le_mk_of_subset (K.chiFamilyE_subset_piSetE hA)).trans_lt
    (K.card_piSetE hA hc fun _ _ => K.card_boolSetE)

end Hstar.KappaDomain.KappaCard
