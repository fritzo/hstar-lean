module

public import Hstar.KappaDomain.ObsSyntax
import Hstar.KappaDomain.ExtOrder

/-!
# Testing the proposed upper bound

The first basis code exposes the greatest closed graph. A singleton
carrier supplies a test for an atom missing from the least fixed point of
join. The test itself lies below identity.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

local notation "TOP" => Top.top

variable (K : KappaCard.{u})

def joinFixE := K.appE K.combY_E K.combJ_E

theorem identity_le_joinFixE : K.combI_E ≤ K.joinFixE := by
  apply K.le_iff_appE.mpr
  intro x
  rw [K.appE_combI, joinFixE, K.appE_joinFix]
  exact le_sup_right

/-- Applying the selector to a strict function and then bottom recovers
the function. The proposed bound loses it. -/
theorem combK_not_le_joinFixE : ¬ K.combK_E ≤ K.joinFixE := by
  let g := K.tranE K.combI_E TOP
  have hg (x) : K.appE g x = K.appE x TOP := by
    rw [show g = _ from rfl, K.appE_combC, K.appE_combI]
  intro h
  have he := K.appE_mono (K.appE_mono (K.appE_mono h (le_refl g))
    (le_refl ⊥)) (le_refl K.combI_E)
  have hi := K.identity_le_joinFixE
  unfold joinFixE at he hi
  rw [K.appE_combK, hg, K.appE_combI, K.appE_joinFix, K.appE_sup, hg, K.appE_bot,
    K.appE_joinFix, sup_bot_eq, sup_bot_eq, K.appE_joinFix, sup_eq_left.mpr hi] at he
  exact K.appE_combY_combJ_ne_top (top_le_iff.mp he)

theorem combJ_not_le_joinFixE : ¬ K.combJ_E ≤ K.joinFixE := by
  rw [K.combJ_E_eq]
  exact fun h => K.combK_not_le_joinFixE (le_sup_left.trans h)

theorem combS_not_le_joinFixE : ¬ K.combS_E ≤ K.joinFixE := by
  let g := K.tranE K.combI_E TOP
  have hg (x) : K.appE g x = K.appE x TOP := by
    rw [show g = _ from rfl, K.appE_combC, K.appE_combI]
  intro h
  have he := K.appE_mono (K.appE_mono (K.appE_mono (K.appE_mono h
    (le_refl K.combI_E)) (le_refl (K.appE K.combK_E K.combI_E))) (le_refl g)) (le_refl ⊥)
  change K.appE (K.appE (K.subsE K.combI_E (K.appE K.combK_E K.combI_E)) g) ⊥ ≤ _ at he
  have hi := K.identity_le_joinFixE
  unfold joinFixE at he hi
  rw [K.appE_combS, K.appE_combI, K.appE_combK, hg, K.appE_combI, K.appE_top,
    K.appE_joinFix, sup_eq_left.mpr hi, K.appE_joinFix, K.appE_sup, K.appE_combK,
    K.appE_joinFix, K.appE_sup, K.appE_sup, hg, K.appE_bot, K.appE_combI,
    K.appE_joinFix, sup_bot_eq, sup_bot_eq, sup_bot_eq] at he
  exact K.appE_combY_combJ_ne_top (top_le_iff.mp he)

theorem no_denote_bound (M : K.Assignment) :
    ¬ ∀ t : SkjlTerm M, t.denote ≤ K.joinFixE :=
  fun h => K.combK_not_le_joinFixE (h .k)

namespace Probe

noncomputable def first : K.Base :=
  wellFounded_lt.min Set.univ (show (Set.univ : Set K.Base).Nonempty from ⟨K.baseZero, trivial⟩)

theorem first_stage : K.stage (first K) = TOP := by
  have hn (j : K.Base) : ¬ j < first K := wellFounded_lt.not_lt_min _ (Set.mem_univ j)
  unfold stage
  rw [WellFounded.fix_eq]
  have he : IsEmpty {j : K.Base // j < first K} := ⟨fun j => hn _ j.property⟩
  simp [K.lam_top, K.toExt_top]

theorem first_code : K.appE (K.basisE (first K)) K.combK_E = TOP := by
  rw [basisE, K.appE_scottPair, K.appE_combK, first_stage]

theorem first_code_not_bounded : ¬ K.basisE (first K) ≤ K.joinFixE := by
  intro h
  have he := K.appE_mono (K.appE_mono h (le_refl K.combK_E)) (le_refl ⊥)
  unfold joinFixE at he
  rw [first_code, K.appE_top, K.appE_joinFix, K.appE_sup, K.appE_joinFix, sup_bot_eq] at he
  have hb : K.appE K.combK_E ⊥ = ⊥ := by
    apply K.extE
    intro x
    rw [K.appE_combK, K.appE_bot]
  rw [hb, sup_bot_eq] at he
  exact K.appE_combY_combJ_ne_top (top_le_iff.mp he)

theorem exists_missing : ∃ b, b ∉ K.joinFixE.val := by
  by_contra! h
  exact K.appE_combY_combJ_ne_top (Subtype.ext (Set.univ_subset_iff.mp fun b _ => h b))

noncomputable def atom := (exists_missing K).choose

noncomputable def point := K.toExt {atom K}

theorem point_ne_bot : point K ≠ ⊥ := by
  have h : atom K ∈ (point K).val := K.le_app_extRetract _ (Set.mem_singleton _)
  intro he
  rw [he, K.val_botE] at h
  exact h

open Classical in
noncomputable def test := K.toExt (K.lam fun x => if atom K ∈ x then {atom K} else ∅)

open Classical in
theorem test_apply (x : K.ExtDomain) :
    K.appE (test K) x = if atom K ∈ x.val then point K else ⊥ := by
  have hc : K.IsKappaCont (fun y => if atom K ∈ y then {atom K} else ∅) := by
    simpa using K.isKappaCont_step ⟨{atom K}, K.small_singleton _⟩ {atom K}
  rw [test, K.appE_toExt, K.app_lam hc]
  split <;> rfl

theorem test_le_identity : test K ≤ K.combI_E := by
  apply K.le_iff_appE.mpr
  intro x
  rw [test_apply, K.appE_combI]
  split
  · rename_i h
    exact (K.app_mono_right K.extRetract (Set.singleton_subset_iff.mpr h)).trans_eq x.property
  · exact bot_le

theorem test_top : K.appE (test K) TOP = point K := by
  rw [test_apply, K.val_topE, ite_eq_left (Set.mem_univ _)]

theorem test_cap : K.appE (test K) K.joinFixE = ⊥ := by
  rw [test_apply, ite_eq_right (show atom K ∉ K.joinFixE.val from (exists_missing K).choose_spec)]

lemma sep_singleton (a : K.ExtDomain) : K.IsKappaSepE {a} := by
  simpa [IsKappaSepE, underlying] using K.isKappaSep_singleton a.val

noncomputable def universeE : K.TarskiUniverseE where
  codes := {K.basisE (first K)}
  codes_sep := sep_singleton K _
  codes_card := by simpa using K.nat_lt 1
  el _ := {test K}
  el_sep _ _ := sep_singleton K _
  el_card _ _ := by simpa using K.nat_lt 1

noncomputable def model : K.Assignment where
  U := universeE K
  level _ := ⟨K.basisE (first K), rfl⟩
  fallback _ := test K

abbrev T := SkjlTerm (model K)

def code : T K := .app .univ .k
def greatest : T K := .app (code K) .k
def read : T K := .app (.app .eps_ (code K)) (.app .k .k)

theorem denote_code : (code K).denote = K.basisE (first K) :=
  (universeE K).app_univOp (model K).level 0

theorem denote_greatest : (greatest K).denote = TOP := by
  rw [greatest, SkjlTerm.denote_app, denote_code]
  exact first_code K

theorem denote_read : (read K).denote = test K := by
  let p := K.appE K.combK_E K.combK_E
  have h : K.TotalBoolE {test K} p := fun _ _ => Or.inl (K.appE_combK _ _)
  have hc : K.basisE (first K) ∈ (universeE K).codes := rfl
  have hw := TarskiUniverseE.eps_witness hc (model K).fallback (p := p) h
    ⟨test K, rfl, K.appE_combK _ _⟩
  rw [read, SkjlTerm.denote_app, SkjlTerm.denote_app, denote_code]
  exact hw.1

end Probe

end Hstar.KappaDomain.KappaCard
