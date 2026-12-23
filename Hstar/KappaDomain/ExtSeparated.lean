module

public import Hstar.KappaDomain.ExtBasic
public import Hstar.KappaDomain.Scott

/-! # Small observations and separated extension on closed graphs -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

local notation "TOP" => Top.top

variable (K : KappaCard.{u})

def underlying (A : Set K.ExtDomain) : Set K.Dom := Subtype.val '' A

abbrev IsKappaSepE (A : Set K.ExtDomain) := K.IsKappaSep (K.underlying A)

def DetectE (x : K.ExtDomain) (P : K.ExtDomain → Prop) :=
  K.Detect x.val fun y => P (K.toExt y)

variable {K} {A : Set K.ExtDomain} {x z : K.ExtDomain} {P Q : K.ExtDomain → Prop}

lemma DetectE.imp (h : K.DetectE x P) (f : ∀ y, P y → Q y) : K.DetectE x Q :=
  Detect.imp h fun _ => f _

lemma DetectE.and (h : K.DetectE x P) (g : K.DetectE x Q) :
    K.DetectE x (fun y => P y ∧ Q y) := Detect.and h g

lemma detectE_all {ι : Type u} (hc : #ι < K.κ) {R : ι → K.ExtDomain → Prop}
    (h : ∀ i, K.DetectE x (R i)) : K.DetectE x (fun y => ∀ i, R i y) :=
  detect_all hc (R := fun i y => R i (K.toExt y)) h

lemma DetectE.pull {f : K.ExtDomain → K.ExtDomain} (h : K.DetectE z P)
    (hf : K.IsKappaContE f) (he : f x = z) : K.DetectE x (fun y => P (f y)) := by
  have hh := Detect.pull h hf (x := x.val) (by rw [K.toExt_val, he])
  exact hh.imp fun _ hy => by rwa [K.toExt_val] at hy

lemma IsKappaSepE.detect (ha : K.IsKappaSepE A) (hx : x ∈ A) :
    K.DetectE x (fun y => y ∈ A → y = x) := by
  obtain ⟨w, hw, hu⟩ := ha _ ⟨x, hx, rfl⟩
  refine ⟨w, hw, fun y hy h => Subtype.ext (hu _ ⟨K.toExt y, h, rfl⟩ ?_)⟩
  exact hy.trans (K.le_app_extRetract y)

lemma sepE_of_detect (h : ∀ a ∈ A, K.DetectE a (fun y => y ∈ A → y = a)) :
    K.IsKappaSepE A := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨w, hw, hp⟩ := h a ha
  refine ⟨w, hw, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ hs
  have he := hp _ hs
  simp only [K.toExt_val] at he
  exact congrArg Subtype.val (he hb)

lemma IsKappaSepE.mono {B : Set K.ExtDomain} (h : K.IsKappaSepE A) (hs : B ⊆ A) :
    K.IsKappaSepE B := IsKappaSep.mono h (Set.image_mono hs)

variable (K)

lemma contE_left (x : K.ExtDomain) : K.IsKappaContE (fun f => K.appE f x) :=
  K.isKappaCont_app (K.isKappaCont_app_right K.extRetract) (K.isKappaCont_const x.val)

lemma contE_right (f : K.ExtDomain) : K.IsKappaContE (K.appE f) :=
  K.isKappaCont_comp (K.isKappaCont_app_right f.val) (K.isKappaCont_app_right K.extRetract)

lemma contE_app {f g : K.ExtDomain → K.ExtDomain} (hf : K.IsKappaContE f)
    (hg : K.IsKappaContE g) : K.IsKappaContE (fun x => K.appE (f x) (g x)) :=
  K.isKappaCont_app hf hg

lemma contE_const (x : K.ExtDomain) : K.IsKappaContE (fun _ => x) := K.isKappaCont_const _

/-- Extend a table of closed values, then close the resulting graph. -/
noncomputable def extFunE (h : K.IsKappaSepE A) (g : K.ExtDomain → K.ExtDomain) :=
  K.toExt (K.extFun h fun a => (g (K.toExt a)).val)

theorem appE_extFunE (h : K.IsKappaSepE A) (g : K.ExtDomain → K.ExtDomain) (hx : x ∈ A) :
    K.appE (K.extFunE h g) x = g x := by
  rw [extFunE, K.appE_toExt, K.app_extFun h _ ⟨x, hx, rfl⟩, K.toExt_val, K.toExt_val]

def boolSetE : Set K.ExtDomain := {K.combF_E, K.combK_E}

theorem combK_E_ne_combF_E : K.combK_E ≠ K.combF_E :=
  fun h => K.app_extRetract_combK_ne_combF (congrArg Subtype.val h)

theorem isKappaSepE_boolSetE : K.IsKappaSepE K.boolSetE := by
  have test (x y : K.ExtDomain) (hx : TOP ≤ K.appE (K.appE x TOP) ⊥)
      (hy : K.appE (K.appE y TOP) ⊥ ≤ ⊥) : ¬ x ≤ y := by
    intro h
    have ht := hx.trans ((K.appE_mono (K.appE_mono h le_rfl) le_rfl).trans hy)
    exact K.topE_not_le_bot ht
  have hk := test K.combK_E K.combF_E (K.appE_combK _ _).ge (K.appE_combF _ _).le
  have hf : ¬ K.combF_E ≤ K.combK_E := by
    intro h
    apply hk
    have hh := K.appE_mono (K.appE_mono h (le_refl (⊥ : K.ExtDomain))) (le_refl TOP)
    rw [K.appE_combF, K.appE_combK] at hh
    exact le_top.trans (hh.trans bot_le)
  obtain ⟨k, hm, hn⟩ := Set.not_subset.mp (show ¬ K.combK_E.val ⊆ K.combF_E.val from hk)
  obtain ⟨f, hm', hn'⟩ := Set.not_subset.mp (show ¬ K.combF_E.val ⊆ K.combK_E.val from hf)
  rintro _ ⟨a, ha, rfl⟩
  simp only [boolSetE, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · refine ⟨⟨{f}, K.small_singleton _⟩, Set.singleton_subset_iff.mpr hm', ?_⟩
    rintro _ ⟨b, hb, rfl⟩ hs
    rcases hb with rfl | hb
    · rfl
    · obtain rfl := Set.mem_singleton_iff.mp hb
      exact (hn' (hs (Set.mem_singleton _))).elim
  · refine ⟨⟨{k}, K.small_singleton _⟩, Set.singleton_subset_iff.mpr hm, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ hs
    rcases hb with rfl | hb
    · exact (hn (hs (Set.mem_singleton _))).elim
    · rw [Set.mem_singleton_iff.mp hb]

noncomputable def chiFunE (h : K.IsKappaSepE A) (S : Set K.ExtDomain) :=
  K.extFunE h fun a => by classical exact if a ∈ S then K.combK_E else K.combF_E

noncomputable def eqOpE (h : K.IsKappaSepE A) :=
  K.extFunE h fun a => K.chiFunE h {a}

theorem appE_chiFunE_mem (h : K.IsKappaSepE A) {S : Set K.ExtDomain}
    (hx : x ∈ A) (hs : x ∈ S) : K.appE (K.chiFunE h S) x = K.combK_E := by
  rw [chiFunE, K.appE_extFunE h _ hx, ite_eq_left hs]

theorem appE_chiFunE_not_mem (h : K.IsKappaSepE A) {S : Set K.ExtDomain}
    (hx : x ∈ A) (hs : x ∉ S) : K.appE (K.chiFunE h S) x = K.combF_E := by
  rw [chiFunE, K.appE_extFunE h _ hx, ite_eq_right hs]

end Hstar.KappaDomain.KappaCard
