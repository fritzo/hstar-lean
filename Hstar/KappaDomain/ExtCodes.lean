module

public import Hstar.KappaDomain.ExtScott

/-!
# A separated family of closed graphs indexed by the entire base

At stage i require a test to succeed at all earlier stages. The test
rejecting everything below stage i distinguishes it from every later stage.
Pair each stage with its rejection test to distinguish earlier stages too.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable (K : KappaCard.{u})

local notation "TOP" => Top.top

open Classical in
noncomputable def reject (x : K.ExtDomain) : K.ExtDomain :=
  K.toExt (K.lam fun y => if y ⊆ x.val then ∅ else Set.univ)

open Classical in
private theorem app_reject (x y : K.ExtDomain) :
    K.appE (K.reject x) y = if y ≤ x then ⊥ else TOP := by
  have hc : K.IsKappaCont (fun z => if z ⊆ x.val then ∅ else Set.univ) := by
    intro z b
    dsimp only
    constructor
    · intro h
      split at h
      · exact h.elim
      · rename_i hn
        obtain ⟨a, ha, hx⟩ := Set.not_subset.mp hn
        refine ⟨⟨{a}, K.small_singleton _⟩, Set.singleton_subset_iff.mpr ha, ?_⟩
        simp [hx]
    · rintro ⟨e, he, hb⟩
      split
      · rename_i hs
        rw [ite_eq_left (he.trans hs)] at hb
        exact hb
      · trivial
  rw [reject, K.appE_toExt, K.app_lam hc]
  split
  · rename_i h
    rw [ite_eq_left (show y ≤ x from h), K.toExt_bot]
  · rename_i h
    rw [ite_eq_right (show ¬ y ≤ x from h), K.toExt_top]

open Classical in
noncomputable def stage : K.Base → K.ExtDomain :=
  wellFounded_lt.fix fun i prev =>
    K.toExt (K.lam fun p => if ∀ j : {j : K.Base // j < i},
      K.baseZero ∈ K.app p (prev j.val j.property).val then Set.univ else ∅)

open Classical in
private theorem app_stage (i : K.Base) (p : K.ExtDomain) :
    K.appE (K.stage i) p = if ∀ j : {j : K.Base // j < i},
      K.baseZero ∈ (K.appE p (K.stage j.val)).val then TOP else ⊥ := by
  have hs : K.stage i = K.toExt (K.lam fun q => if ∀ j : {j : K.Base // j < i},
      K.baseZero ∈ K.app q (K.stage j.val).val then Set.univ else ∅) := by
    unfold stage
    rw [WellFounded.fix_eq]
  rw [hs, K.appE_toExt, K.app_lam (K.isKappaCont_forall_mem_app (ι := {j : K.Base // j < i}) (K.card_Iio_lt i)
    (fun j => (K.stage j.val).val) K.baseZero Set.univ)]
  change K.toExt (if ∀ j : {j : K.Base // j < i},
    K.baseZero ∈ (K.appE p (K.stage j.val)).val then Set.univ else ∅) = _
  split
  · exact K.toExt_top
  · exact K.toExt_bot

private theorem stage_test (i : K.Base) :
    K.appE (K.stage i) (K.reject (K.stage i)) = TOP ∧
    ∀ j, i < j → K.appE (K.stage j) (K.reject (K.stage i)) = ⊥ := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    constructor
    · rw [K.app_stage]
      apply ite_eq_left
      intro j
      have hn : ¬ K.stage j.val ≤ K.stage i := by
        intro h
        have he := K.appE_mono h (le_refl (K.reject (K.stage j.val)))
        rw [(ih j.val j.property).1, (ih j.val j.property).2 i j.property] at he
        exact K.topE_not_le_bot he
      rw [K.app_reject, ite_eq_right hn, K.val_topE]
      trivial
    · intro j hj
      rw [K.app_stage]
      apply ite_eq_right
      intro h
      have he := h ⟨i, hj⟩
      simp only [K.app_reject, le_refl, ↓reduceIte, K.val_botE] at he
      exact he

/-- A closed code for each base index. -/
noncomputable def basisE (i : K.Base) :=
  K.scottPairE (K.stage i) (K.reject (K.stage i))

theorem detect_basisE (i : K.Base) :
    K.DetectE (K.basisE i) (fun y => ∀ j, K.basisE j = y → j = i) := by
  let test := fun j y => K.appE (K.appE y K.combK_E) (K.reject (K.stage j))
  have ht (j) : K.IsKappaContE (test j) :=
    K.contE_app (K.contE_left _) (K.contE_const _)
  have he (j k) : test j (K.basisE k) = K.appE (K.stage k) (K.reject (K.stage j)) := by
    unfold test basisE
    rw [K.appE_scottPair, K.appE_combK]
  let check := fun j y => K.appE (K.appE y K.combF_E) (K.stage j)
  have hc (j) : K.IsKappaContE (check j) :=
    K.contE_app (K.contE_left _) (K.contE_const _)
  have eq (j k) : check j (K.basisE k) = K.appE (K.reject (K.stage k)) (K.stage j) := by
    unfold check basisE
    rw [K.appE_scottPair, K.appE_combF]
  have earlier (j : {j : K.Base // j < i}) : check j.val (K.basisE i) = TOP := by
    rw [eq, K.app_reject]
    apply ite_eq_right
    intro h
    have hh := K.appE_mono h (le_refl (K.reject (K.stage j.val)))
    rw [(K.stage_test j.val).1, (K.stage_test j.val).2 i j.property] at hh
    exact K.topE_not_le_bot hh
  refine ((K.detect_topE.pull (ht i) ((he i i).trans (K.stage_test i).1)).and
    (detectE_all (K.card_Iio_lt i) fun j => K.detect_topE.pull (hc j.val) (earlier j))).imp ?_
  rintro _ ⟨h, g⟩ j rfl
  rcases lt_trichotomy j i with hj | hj | hj
  · have hh := g ⟨j, hj⟩
    simp only [eq, K.app_reject, le_refl, ↓reduceIte, K.val_botE] at hh
    exact hh.elim
  · exact hj
  · rw [he, (K.stage_test i).2 j hj, K.val_botE] at h
    exact h.elim

theorem basisE_injective : Function.Injective K.basisE := by
  intro i j h
  obtain ⟨_, hw, hp⟩ := K.detect_basisE j
  exact hp _ hw i (h.trans (K.toExt_val _).symm)

theorem isKappaSepE_basisE : K.IsKappaSepE (Set.range K.basisE) := by
  apply sepE_of_detect
  rintro _ ⟨i, rfl⟩
  refine (K.detect_basisE i).imp ?_
  rintro _ h ⟨j, rfl⟩
  rw [h j rfl]

end Hstar.KappaDomain.KappaCard
