module

public import Hstar.KappaDomain.Separated

/-!
# Closure of kappa-separated families under Lean's type formers

We verify closure of `< κ`-sized `κ`-separated families under:
1. **Scott `Nat`** (`zero = K`, `succ n = λ _ s. s n`): `κ`-separated with
   1-element witnesses, and `#natSet < κ` whenever `ℵ₀ < κ` (inaccessible).
2. **`RESTRICT_A` and `PI A B`**:
   - `restrictOp hA := λ f x. ⋃ (a : A) (_ : sepWit a ⊆ x), app f a` is
     `κ`-continuous in `f` and `x`, idempotent, and satisfies exact typed
     `funext`: `(∀ a ∈ A, app f a = app g a) ↔ app (restrictOp hA) f = app (restrictOp hA) g`.
   - `piSet hA B` is `κ`-separated (including `A = ∅`!) AND `#(piSet hA B) < κ`
     when `#A < κ` and `∀ a ∈ A, #(B a) < κ` (using regularity + strong limit).
3. **Counterexamples to two naive constructions**:
   - `naiveRestrict_funext_fails`: `λ x. χ_A x (f x) F` FAILS typed `funext`
     even on `A = {K}`, because `χ_A` does not project `x ⊃ a` back to `a`.
   - `untagged_union_not_antichain`: an untagged ambient union `U` containing
     `PI {K} (fun _ => BOOL)` and `PI BOOL (fun _ => BOOL)` (or `PI ∅ ...`)
     is NOT an antichain, hence NOT `κ`-separated.
4. **Universe `Type u` via characteristic functions on a `κ`-separated `U`
   and Tarski-style uniform combinators**:
   - For any `κ`-separated `U` with `#U < κ`, `{ chiFun hU S | S ⊆ U }` is
     `κ`-separated of size `2 ^ #U < κ`.
   - For any Tarski-style universe `(U, El)` where `U` is `κ`-separated of size
     `< κ` and each `El c` is `κ`-separated of size `< κ`, the type-indexed
     operators `RESTRICT`, `FORALL`, `EQ`, `EPS` are uniformly `κ`-continuous
     combinators in `P(κ)`.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal Ordinal

universe u

/-! ### Scott `Nat` -/

/-- Scott-encoded natural numbers in `P(κ)`: `0 = K`, `succ n = λ _ s. s n`. -/
def scottNat (K : KappaCard.{u}) : ℕ → K.Dom
  | 0 => K.combK
  | n + 1 => K.lam (fun _ => K.lam (fun s => K.app s (K.scottNat n)))

/-- 1-element separating witness atom for `scottNat n`. -/
noncomputable def scottNatAtom (K : KappaCard.{u}) : ℕ → K.Base
  | 0 => K.witKAtom
  | n + 1 =>
    let e_s : K.Small :=
      ⟨{K.code (⟨{K.scottNatAtom n}, K.small_singleton _⟩, K.baseZero)}, K.small_singleton _⟩
    K.code (K.emptySmall, K.code (e_s, K.baseZero))

lemma scottNatAtom_mem_iff (K : KappaCard.{u}) :
    ∀ n m : ℕ, K.scottNatAtom n ∈ K.scottNat m ↔ m = n := by
  intro n
  induction n with
  | zero =>
    intro m
    cases m with
    | zero =>
      simpa [scottNatAtom, scottNat] using K.witKAtom_mem_combK
    | succ m =>
      simp [scottNatAtom, witKAtom, scottNat, K.mem_lam_code, app, emptySmall]
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      simp [scottNatAtom, scottNat, combK, emptySmall, K.mem_lam_code]
    | succ m =>
      simp only [scottNatAtom, scottNat, K.mem_lam_code, app, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Nat.succ.injEq]
      constructor
      · rintro ⟨e, hesub, hcode⟩
        have heq := K.code.injective hcode
        have he : e = ⟨{K.scottNatAtom n}, K.small_singleton _⟩ := congrArg Prod.fst heq
        rw [he] at hesub
        exact (ih m).mp (hesub (Set.mem_singleton _))
      · intro hmn
        subst hmn
        refine ⟨⟨{K.scottNatAtom m}, K.small_singleton _⟩,
          Set.singleton_subset_iff.mpr ((ih m).mpr rfl), rfl⟩

/-- The set of Scott-encoded natural numbers in `P(κ)`. -/
def natSet (K : KappaCard.{u}) : Set K.Dom := Set.range K.scottNat

/-- Scott `Nat` is `κ`-separated with 1-element witnesses. -/
theorem isKappaSep_natSet (K : KappaCard.{u}) : K.IsKappaSep K.natSet := by
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨{K.scottNatAtom n}, K.small_singleton _⟩,
    Set.singleton_subset_iff.mpr ((K.scottNatAtom_mem_iff n n).mpr rfl), ?_⟩
  rintro _ ⟨m, rfl⟩ hsub
  have hmn : m = n := (K.scottNatAtom_mem_iff n m).mp (hsub (Set.mem_singleton _))
  rw [hmn]

/-- For any uncountable `κ` (e.g. strongly inaccessible), `#natSet < κ`. -/
theorem card_natSet (K : KappaCard.{u}) (hω : ℵ₀ < K.κ) : #(K.natSet) < K.κ := by
  calc
    #(K.natSet) ≤ #(ULift.{u} ℕ) := by
      have h : #(Set.range K.scottNat) ≤ Cardinal.lift.{u} #ℕ := by
        simpa using Cardinal.mk_range_le_lift (f := K.scottNat)
      simpa [natSet] using h
    _ = ℵ₀ := by simp
    _ < K.κ := hω

/-! ### `RESTRICT_A` and `PI A B` -/

/-- Domain-restriction combinator
`RESTRICT_A := λ f x. ⋃ (a : A), if sepWit a ⊆ x then app f a else ∅`.
Unlike `λ x. χ_A x (f x) F`, this depends ONLY on `{ app f a | a ∈ A }`. -/
noncomputable def restrictOp (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A) : K.Dom :=
  K.lam (fun f => K.extFun hA (fun a => K.app f a))

lemma isKappaCont_restrictOp_body (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A) :
    K.IsKappaCont (fun f => K.extFun hA (fun a => K.app f a)) := by
  refine K.isKappaCont_lam (fun x => K.isKappaCont_iUnion (fun a => ?_))
  by_cases hsub : (K.sepWit hA a).1 ⊆ x
  · simpa [hsub] using K.isKappaCont_app_left a.1
  · simpa [hsub] using K.isKappaCont_const ∅

lemma app_restrictOp (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A) (f : K.Dom) :
    K.app (K.restrictOp hA) f = K.extFun hA (fun a => K.app f a) :=
  K.app_lam (K.isKappaCont_restrictOp_body hA) f

theorem app_restrictOp_mem (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (f : K.Dom) {a : K.Dom} (ha : a ∈ A) :
    K.app (K.app (K.restrictOp hA) f) a = K.app f a := by
  rw [K.app_restrictOp hA f]
  exact K.app_extFun hA (fun a => K.app f a) ha

/-- Exact typed `funext` for `restrictOp`: two restricted functions are equal in `P(κ)`
iff they agree on every `a ∈ A`. -/
theorem restrictOp_funext (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (f g : K.Dom) :
    K.app (K.restrictOp hA) f = K.app (K.restrictOp hA) g ↔
      ∀ a ∈ A, K.app f a = K.app g a := by
  constructor
  · intro heq a ha
    have := congrArg (fun h => K.app h a) heq
    simpa [K.app_restrictOp_mem hA _ ha] using this
  · intro hfg
    rw [K.app_restrictOp hA f, K.app_restrictOp hA g]
    ext z
    simp only [extFun, lam, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rwa [← hfg a.1 a.2]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rwa [hfg a.1 a.2]⟩

/-- `restrictOp` is idempotent. -/
theorem app_restrictOp_idem (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A) (f : K.Dom) :
    K.app (K.restrictOp hA) (K.app (K.restrictOp hA) f) = K.app (K.restrictOp hA) f :=
  (K.restrictOp_funext hA _ _).mpr (fun _ ha => K.app_restrictOp_mem hA f ha)

/-- Dependent product `PI A B = { RESTRICT_A f | ∀ a ∈ A, app f a ∈ B a }`. -/
def piSet (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (B : K.Dom → Set K.Dom) : Set K.Dom :=
  { h | ∃ f : K.Dom, (∀ a ∈ A, K.app f a ∈ B a) ∧ h = K.app (K.restrictOp hA) f }

/-- `PI ∅ B = {∅}` is a singleton (and trivially `κ`-separated). -/
theorem piSet_empty (K : KappaCard.{u}) (B : K.Dom → Set K.Dom) :
    K.piSet K.isKappaSep_empty B = {∅} := by
  ext h
  simp only [piSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, _, rfl⟩
    rw [K.app_restrictOp K.isKappaSep_empty f]
    ext g
    simp [extFun, lam]
  · rintro rfl
    refine ⟨∅, fun _ ha => False.elim ha, ?_⟩
    rw [K.app_restrictOp K.isKappaSep_empty ∅]
    ext g
    simp [extFun, lam]

/-- `PI A B` is `κ`-separated whenever `A` and each `B a` are `κ`-separated and `#A < κ`. -/
theorem isKappaSep_piSet (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (hcardA : #A < K.κ) {B : K.Dom → Set K.Dom} (hB : ∀ a ∈ A, K.IsKappaSep (B a)) :
    K.IsKappaSep (K.piSet hA B) := by
  rintro _ ⟨f, hf, rfl⟩
  let W : Set K.Base :=
    ⋃ a : A, Set.image (fun b => K.code (K.sepWit hA a, b))
      (K.sepWit (hB a.1 a.2) ⟨K.app f a.1, hf a.1 a.2⟩).1
  have hWcard : #W < K.κ := by
    refine K.small_iUnion hcardA (fun a => ?_)
    exact (Cardinal.mk_image_le).trans_lt (K.sepWit (hB a.1 a.2) ⟨K.app f a.1, hf a.1 a.2⟩).2
  refine ⟨⟨W, hWcard⟩, ?_, ?_⟩
  · intro g hg
    rcases Set.mem_iUnion.mp hg with ⟨a, b, hb, rfl⟩
    rw [K.app_restrictOp hA f, extFun, K.mem_lam_code]
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    simp only [Set.Subset.rfl, ↓reduceIte]
    exact K.sepWit_sub (hB a.1 a.2) ⟨K.app f a.1, hf a.1 a.2⟩ hb
  · rintro _ ⟨g, hg, rfl⟩ hWsub
    rw [K.restrictOp_funext hA g f]
    intro a ha
    have hsubB : (K.sepWit (hB a ha) ⟨K.app f a, hf a ha⟩).1 ⊆ K.app g a := by
      intro b hb
      have hmemW : K.code (K.sepWit hA ⟨a, ha⟩, b) ∈ W :=
        Set.mem_iUnion.mpr ⟨⟨a, ha⟩, b, hb, rfl⟩
      have hmemg : K.code (K.sepWit hA ⟨a, ha⟩, b) ∈ K.app (K.restrictOp hA) g := hWsub hmemW
      have hbg : b ∈ K.app (K.app (K.restrictOp hA) g) a :=
        ⟨K.sepWit hA ⟨a, ha⟩, K.sepWit_sub hA ⟨a, ha⟩, hmemg⟩
      rwa [K.app_restrictOp_mem hA g ha] at hbg
    exact K.sepWit_unique (hB a ha) ⟨K.app f a, hf a ha⟩ (hg a ha) hsubB

/-- `#(PI A B) < κ` whenever `#A < κ` and `∀ a ∈ A, #(B a) < κ`
(using regularity + strong limit of `κ`). -/
theorem card_piSet (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (hcardA : #A < K.κ) {B : K.Dom → Set K.Dom} (hcardB : ∀ a ∈ A, #(B a) < K.κ) :
    #(K.piSet hA B) < K.κ := by
  let eval : K.piSet hA B → ∀ a : A, B a :=
    fun h a => ⟨K.app h.1 a.1, by
      rcases h.2 with ⟨f, hf, heq⟩
      rw [heq, K.app_restrictOp_mem hA f a.2]
      exact hf a.1 a.2⟩
  have heval : Function.Injective eval := by
    rintro ⟨h1, ⟨f1, _, rfl⟩⟩ ⟨h2, ⟨f2, _, rfl⟩⟩ h
    apply Subtype.ext
    rw [K.restrictOp_funext hA f1 f2]
    intro a ha
    have ha' := congrArg (fun k => (k ⟨a, ha⟩).1) h
    simpa [eval, K.app_restrictOp_mem hA _ ha] using ha'
  have h1 : #(K.piSet hA B) ≤ Cardinal.prod (fun a : A => #(B a.1)) := by
    rw [← Cardinal.mk_pi]
    exact Cardinal.mk_le_of_injective heval
  let μ : Cardinal.{u} := ⨆ a : A, #(B a.1)
  have hμ : μ < K.κ := by
    apply Cardinal.iSup_lt_of_lt_cof_ord
    · rw [K.cof_ord]
      exact hcardA
    · intro a
      exact hcardB a.1 a.2
  have hprod : Cardinal.prod (fun a : A => #(B a.1)) ≤ μ ^ #A := by
    calc
      Cardinal.prod (fun a : A => #(B a.1))
        ≤ Cardinal.prod (fun _ : A => μ) :=
          Cardinal.prod_le_prod _ _ (fun a => le_ciSup Cardinal.bddAbove_of_small a)
      _ = μ ^ #A := by simp
  let m : Cardinal.{u} := max μ #A
  have hm : m < K.κ := max_lt hμ hcardA
  have hpow : μ ^ #A < K.κ := by
    calc
      μ ^ #A ≤ m ^ m := by
        exact (Cardinal.power_le_power_right (le_max_left μ #A)).trans
          (by
            by_cases hm0 : m = 0
            · have hμ0 : μ = 0 := le_antisymm ((le_max_left μ #A).trans hm0.le) zero_le
              have hA0 : #A = 0 := le_antisymm ((le_max_right μ #A).trans hm0.le) zero_le
              simp [hm0, hA0]
            · exact Cardinal.power_le_power_left hm0 (le_max_right μ #A))
      _ ≤ (2 ^ m) ^ m := Cardinal.power_le_power_right (Cardinal.cantor m).le
      _ = 2 ^ (m * m) := Cardinal.power_mul.symm
      _ < K.κ := K.two_power_lt (Cardinal.mul_lt_of_lt K.aleph0_le hm hm)
  exact (h1.trans hprod).trans_lt hpow

/-! ### Counterexamples to naive `RESTRICT χ_A` and untagged ambient union `U` -/

/-- Naive restriction `λ x. χ_A x (f x) F` using a characteristic function `χ_A`. -/
def naiveRestrict (K : KappaCard.{u}) (chiA f : K.Dom) : K.Dom :=
  K.lam (fun x => K.app (K.app (K.app chiA x) (K.app f x)) K.combF)

/-- Counterexample: `naiveRestrict` FAILS typed `funext` even on `A = {K}`!
Two functions `f, g` agree on `K` (`app f K = K = app g K`), yet
`naiveRestrict chiA f ≠ naiveRestrict chiA g` because `chiA (K ∪ {witFAtom}) = K`
does not project `K ∪ {witFAtom}` back to `K`. -/
theorem naiveRestrict_funext_fails (K : KappaCard.{u}) :
    let A : Set K.Dom := {K.combK}
    let hA : K.IsKappaSep A := K.isKappaSep_singleton K.combK
    let chiA : K.Dom := K.chiFun hA A
    let f : K.Dom := K.lam (fun _ => K.combK)
    let g : K.Dom := K.lam (fun x =>
      K.combK ∪ by classical exact if ({K.witFAtom} : Set K.Base) ⊆ x then K.combF else ∅)
    (∀ a ∈ A, K.app f a = K.app g a) ∧
      K.naiveRestrict chiA f ≠ K.naiveRestrict chiA g := by
  classical
  intro A hA chiA f g
  have hfcont : K.IsKappaCont (fun _ => K.combK) := K.isKappaCont_const K.combK
  have hgcont : K.IsKappaCont (fun x =>
      K.combK ∪ by classical exact if ({K.witFAtom} : Set K.Base) ⊆ x then K.combF else ∅) :=
    K.isKappaCont_union (K.isKappaCont_const K.combK)
      (K.isKappaCont_step ⟨{K.witFAtom}, K.small_singleton _⟩ K.combF)
  have hagree : ∀ a ∈ A, K.app f a = K.app g a := by
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    rw [K.app_lam hfcont, K.app_lam hgcont]
    have hnot : ¬ ({K.witFAtom} : Set K.Base) ⊆ K.combK := by
      rw [Set.singleton_subset_iff]
      exact K.witFAtom_not_mem_combK
    simp [hnot]
  refine ⟨hagree, ?_⟩
  intro heq
  let x : K.Dom := K.combK ∪ {K.witFAtom}
  have hchix : K.app chiA x = K.combK := by
    have hle : K.combK ⊆ K.app chiA x := by
      rw [← K.app_chiFun_mem hA (Set.mem_singleton K.combK) (Set.mem_singleton K.combK)]
      exact K.app_mono_right chiA Set.subset_union_left
    have hge : K.app chiA x ⊆ K.combK := by
      dsimp only [chiA]
      rw [chiFun, K.app_extFun_eq hA _ x]
      refine Set.iUnion_subset (fun a => ?_)
      have ha : a.1 = K.combK := Set.mem_singleton_iff.mp a.2
      by_cases hsub : (K.sepWit hA a).1 ⊆ x
      · simp [hsub, ha, A]
      · simp [hsub]
    exact Set.Subset.antisymm hge hle
  have hcontF : K.IsKappaCont (fun y => K.app (K.app (K.app chiA y) (K.app f y)) K.combF) :=
    K.isKappaCont_app
      (K.isKappaCont_app (K.isKappaCont_app_right chiA) (K.isKappaCont_app_right f))
      (K.isKappaCont_const K.combF)
  have hcontG : K.IsKappaCont (fun y => K.app (K.app (K.app chiA y) (K.app g y)) K.combF) :=
    K.isKappaCont_app
      (K.isKappaCont_app (K.isKappaCont_app_right chiA) (K.isKappaCont_app_right g))
      (K.isKappaCont_const K.combF)
  have happ := congrArg (fun h => K.app h x) heq
  rw [naiveRestrict, naiveRestrict, K.app_lam hcontF, K.app_lam hcontG, hchix,
    K.app_combK, K.app_combK, K.app_lam hfcont, K.app_lam hgcont] at happ
  have hsubx : ({K.witFAtom} : Set K.Base) ⊆ x :=
    Set.singleton_subset_iff.mpr (Set.mem_union_right _ (Set.mem_singleton _))
  simp only [hsubx, ↓reduceIte] at happ
  have hmem : K.witFAtom ∈ K.combK := by
    rw [happ]
    exact Set.mem_union_right _ K.witFAtom_mem_combF
  exact K.witFAtom_not_mem_combK hmem

/-- Counterexample: an untagged ambient union containing `PI ∅ (fun _ => BOOL)`
and `BOOL` is NOT `κ`-separated, because `∅ ∈ PI ∅ _` and `∅ ⊆ K`. -/
theorem untagged_union_not_kappaSep (K : KappaCard.{u}) :
    ¬ K.IsKappaSep (K.piSet K.isKappaSep_empty (fun _ => K.boolSet) ∪ K.boolSet) := by
  intro hsep
  have h0 : (∅ : K.Dom) ∈ K.piSet K.isKappaSep_empty (fun _ => K.boolSet) ∪ K.boolSet := by
    rw [K.piSet_empty]
    exact Set.mem_union_left _ (Set.mem_singleton ∅)
  have hK : K.combK ∈ K.piSet K.isKappaSep_empty (fun _ => K.boolSet) ∪ K.boolSet :=
    Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heq : (∅ : K.Dom) = K.combK := hsep.antichain h0 hK (Set.empty_subset _)
  have : K.witKAtom ∈ (∅ : K.Dom) := heq ▸ K.witKAtom_mem_combK
  exact this

/-! ### `Type u`: characteristic family on a `κ`-separated `U` & Tarski-style universe -/

/-- Family of characteristic functions `{ χ_{U, S} | S ⊆ U }` over a `κ`-separated `U`. -/
def chiFamily (K : KappaCard.{u}) {U : Set K.Dom} (hU : K.IsKappaSep U) : Set K.Dom :=
  { f | ∃ S : Set K.Dom, S ⊆ U ∧ f = K.chiFun hU S }

/-- Every `chiFun hU S` belongs to `PI U (fun _ => BOOL)`. -/
lemma chiFamily_subset_piSet (K : KappaCard.{u}) {U : Set K.Dom} (hU : K.IsKappaSep U) :
    K.chiFamily hU ⊆ K.piSet hU (fun _ => K.boolSet) := by
  rintro _ ⟨S, _, rfl⟩
  refine ⟨K.chiFun hU S, fun a ha => ?_, ?_⟩
  · by_cases hS : a ∈ S
    · rw [K.app_chiFun_mem hU ha hS]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rw [K.app_chiFun_not_mem hU ha hS]
      exact Set.mem_insert _ _
  · rw [K.app_restrictOp hU]
    ext g
    conv_lhs => rw [chiFun]
    simp only [extFun, lam, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine exists_congr (fun a => ?_)
    have hev : K.app (K.chiFun hU S) a.1 =
        (by classical exact if a.1 ∈ S then K.combK else K.combF) := by
      rw [chiFun, K.app_extFun hU _ a.2]
    rw [hev]

/-- If `U` is `κ`-separated with `#U < κ`, then `{ χ_{U, S} | S ⊆ U }` is
`κ`-separated and has cardinality `< κ`. -/
theorem isKappaSep_chiFamily (K : KappaCard.{u}) {U : Set K.Dom} (hU : K.IsKappaSep U)
    (hcardU : #U < K.κ) : K.IsKappaSep (K.chiFamily hU) :=
  (K.isKappaSep_piSet hU hcardU (fun _ _ => K.isKappaSep_boolSet)).mono
    (K.chiFamily_subset_piSet hU)

theorem card_chiFamily (K : KappaCard.{u}) {U : Set K.Dom} (hU : K.IsKappaSep U)
    (hcardU : #U < K.κ) : #(K.chiFamily hU) < K.κ :=
  (Cardinal.mk_le_mk_of_subset (K.chiFamily_subset_piSet hU)).trans_lt
    (K.card_piSet hU hcardU (fun _ _ => K.card_boolSet))

/-- Distinct subsets of a `κ`-separated `U` have distinct characteristic functions. -/
theorem chiFun_injective (K : KappaCard.{u}) {U : Set K.Dom} (hU : K.IsKappaSep U)
    {S T : Set K.Dom} (hS : S ⊆ U) (hT : T ⊆ U)
    (heq : K.chiFun hU S = K.chiFun hU T) : S = T := by
  ext a
  constructor
  · intro ha
    by_contra hna
    have h1 := K.app_chiFun_mem hU (hS ha) ha
    have h2 := K.app_chiFun_not_mem hU (hS ha) hna
    exact K.combK_ne_combF (h1.symm.trans ((congrArg (fun f => K.app f a) heq).trans h2))
  · intro ha
    by_contra hna
    have h1 := K.app_chiFun_not_mem hU (hT ha) hna
    have h2 := K.app_chiFun_mem hU (hT ha) ha
    exact K.combK_ne_combF (h2.symm.trans ((congrArg (fun f => K.app f a) heq.symm).trans h1))

/-- A Tarski-style universe inside `P(κ)`: a `< κ`-sized `κ`-separated family of
type codes `codes`, together with a `< κ`-sized `κ`-separated carrier `el c` for
each code `c ∈ codes`. Because `codes` is `κ`-separated, every type-indexed
operator (`RESTRICT`, `FORALL`, `EQ`, `EPS`) is uniformly a single `κ`-continuous
combinator in `P(κ)`. -/
structure TarskiUniverse (K : KappaCard.{u}) where
  /-- The `κ`-separated family of type codes. -/
  codes : Set K.Dom
  /-- `codes` is `κ`-separated. -/
  codes_sep : K.IsKappaSep codes
  /-- `#codes < κ`. -/
  codes_card : #codes < K.κ
  /-- Decoding each type code to its `κ`-separated carrier. -/
  el : K.Dom → Set K.Dom
  /-- Every decoded carrier is `κ`-separated. -/
  el_sep : ∀ c ∈ codes, K.IsKappaSep (el c)
  /-- Every decoded carrier has size `< κ`. -/
  el_card : ∀ c ∈ codes, #(el c) < K.κ

namespace TarskiUniverse

/-- Uniform `RESTRICT` combinator over a Tarski universe `U`. -/
noncomputable def uniformRestrict {K : KappaCard.{u}} (U : K.TarskiUniverse) : K.Dom :=
  K.extFun U.codes_sep (fun c => by
    classical
    exact if hc : c ∈ U.codes then K.restrictOp (U.el_sep c hc) else ∅)

/-- Uniform `FORALL` combinator over a Tarski universe `U`. -/
noncomputable def uniformForall {K : KappaCard.{u}} (U : K.TarskiUniverse) : K.Dom :=
  K.extFun U.codes_sep (fun c => K.forallOp (U.el c))

/-- Uniform `EQ` combinator over a Tarski universe `U`. -/
noncomputable def uniformEq {K : KappaCard.{u}} (U : K.TarskiUniverse) : K.Dom :=
  K.extFun U.codes_sep (fun c => by
    classical
    exact if hc : c ∈ U.codes then K.eqOp (U.el_sep c hc) else ∅)

/-- Uniform `EPS` combinator over a Tarski universe `U`. -/
noncomputable def uniformEps {K : KappaCard.{u}} (U : K.TarskiUniverse)
    (default : K.Dom → K.Dom) : K.Dom :=
  K.extFun U.codes_sep (fun c => K.epsOp (U.el c) (default c))

theorem app_uniformRestrict {K : KappaCard.{u}} (U : K.TarskiUniverse)
    {c : K.Dom} (hc : c ∈ U.codes) :
    K.app U.uniformRestrict c = K.restrictOp (U.el_sep c hc) := by
  rw [uniformRestrict, K.app_extFun U.codes_sep _ hc]
  simp [hc]

theorem app_uniformForall {K : KappaCard.{u}} (U : K.TarskiUniverse)
    {c : K.Dom} (hc : c ∈ U.codes) :
    K.app U.uniformForall c = K.forallOp (U.el c) :=
  K.app_extFun U.codes_sep _ hc

theorem app_uniformEq {K : KappaCard.{u}} (U : K.TarskiUniverse)
    {c : K.Dom} (hc : c ∈ U.codes) :
    K.app U.uniformEq c = K.eqOp (U.el_sep c hc) := by
  rw [uniformEq, K.app_extFun U.codes_sep _ hc]
  simp [hc]

theorem app_uniformEps {K : KappaCard.{u}} (U : K.TarskiUniverse)
    (default : K.Dom → K.Dom) {c : K.Dom} (hc : c ∈ U.codes) :
    K.app (U.uniformEps default) c = K.epsOp (U.el c) (default c) :=
  K.app_extFun U.codes_sep _ hc

/-- Any `< κ`-sized family `C` of `< κ`-sized `κ`-separated carriers admits an
extensional `TarskiUniverse` whose codes are singletons `{b}` in `P(κ)`, so
identically-shaped carriers (`Bool` and `Coin`, `Prop` and `Bool`, `Group` and
`AddGroup`) receive the exact same type code. -/
noncomputable def carrierEmb (K : KappaCard.{u}) (C : Set (Set K.Dom))
    (hcardC : #C < K.κ) : C ↪ K.Base :=
  Classical.choice ((Cardinal.le_def C K.Base).mp (hcardC.le.trans_eq K.mk_base.symm))

/-- Extensional `TarskiUniverse` built from any `< κ`-sized family `C` of
`< κ`-sized `κ`-separated carriers. -/
noncomputable def ofCarriers (K : KappaCard.{u}) (C : Set (Set K.Dom))
    (hcardC : #C < K.κ)
    (hsep : ∀ A ∈ C, K.IsKappaSep A)
    (hcard : ∀ A ∈ C, #A < K.κ) : K.TarskiUniverse := by
  classical
  let emb : C ↪ K.Base := carrierEmb K C hcardC
  refine
    { codes := { c | ∃ A : C, c = {emb A} }
      codes_sep := ?_
      codes_card := ?_
      el := fun c => if h : ∃ A : C, c = {emb A} then h.choose.1 else ∅
      el_sep := ?_
      el_card := ?_ }
  · intro c hc
    rcases hc with ⟨A, rfl⟩
    refine ⟨⟨{emb A}, K.small_singleton (emb A)⟩, subset_rfl, ?_⟩
    rintro d ⟨B, rfl⟩ hsub
    have heq : emb A = emb B := Set.mem_singleton_iff.mp (hsub (Set.mem_singleton _))
    rw [heq]
  · let f : C → { c : K.Dom | ∃ A : C, c = {emb A} } := fun A => ⟨{emb A}, A, rfl⟩
    have hf : Function.Surjective f := by
      rintro ⟨_, A, rfl⟩
      exact ⟨A, rfl⟩
    exact (Cardinal.mk_le_of_surjective hf).trans_lt hcardC
  · rintro c ⟨A, rfl⟩
    have hex : ∃ B : C, ({emb A} : K.Dom) = {emb B} := ⟨A, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hsep hex.choose.1 hex.choose.2
  · rintro c ⟨A, rfl⟩
    have hex : ∃ B : C, ({emb A} : K.Dom) = {emb B} := ⟨A, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hcard hex.choose.1 hex.choose.2

/-- Extensionality of `ofCarriers`: distinct codes have distinct carriers
(equivalently, equal carriers receive the exact same type code). -/
theorem ofCarriers_el_inj (K : KappaCard.{u}) (C : Set (Set K.Dom))
    (hcardC : #C < K.κ) (hsep : ∀ A ∈ C, K.IsKappaSep A) (hcard : ∀ A ∈ C, #A < K.κ)
    {c₁ c₂ : K.Dom}
    (hc₁ : c₁ ∈ (ofCarriers K C hcardC hsep hcard).codes)
    (hc₂ : c₂ ∈ (ofCarriers K C hcardC hsep hcard).codes)
    (heq : (ofCarriers K C hcardC hsep hcard).el c₁ =
      (ofCarriers K C hcardC hsep hcard).el c₂) :
    c₁ = c₂ := by
  classical
  dsimp only [ofCarriers] at hc₁ hc₂ heq
  rcases hc₁ with ⟨A₁, rfl⟩
  rcases hc₂ with ⟨A₂, rfl⟩
  have h1 : ∃ B : C, ({carrierEmb K C hcardC A₁} : K.Dom) = {carrierEmb K C hcardC B} :=
    ⟨A₁, rfl⟩
  have h2 : ∃ B : C, ({carrierEmb K C hcardC A₂} : K.Dom) = {carrierEmb K C hcardC B} :=
    ⟨A₂, rfl⟩
  simp only [h1, h2, ↓reduceDIte] at heq
  have hA : h1.choose = h2.choose := Subtype.ext heq
  exact h1.choose_spec.trans (hA ▸ h2.choose_spec.symm)

/-- The decoded carriers of `ofCarriers` are exactly `C`. -/
theorem ofCarriers_el_image (K : KappaCard.{u}) (C : Set (Set K.Dom))
    (hcardC : #C < K.κ) (hsep : ∀ A ∈ C, K.IsKappaSep A) (hcard : ∀ A ∈ C, #A < K.κ) :
    (ofCarriers K C hcardC hsep hcard).el '' (ofCarriers K C hcardC hsep hcard).codes = C := by
  classical
  ext S
  constructor
  · rintro ⟨c, hc, rfl⟩
    dsimp only [ofCarriers] at hc ⊢
    rcases hc with ⟨A, rfl⟩
    have h1 : ∃ B : C, ({carrierEmb K C hcardC A} : K.Dom) = {carrierEmb K C hcardC B} :=
      ⟨A, rfl⟩
    simp only [h1, ↓reduceDIte]
    exact h1.choose.2
  · intro hS
    refine ⟨{carrierEmb K C hcardC ⟨S, hS⟩}, ⟨⟨S, hS⟩, rfl⟩, ?_⟩
    dsimp only [ofCarriers]
    have h1 : ∃ B : C, ({carrierEmb K C hcardC ⟨S, hS⟩} : K.Dom) = {carrierEmb K C hcardC B} :=
      ⟨⟨S, hS⟩, rfl⟩
    simp only [h1, ↓reduceDIte]
    have hbe : carrierEmb K C hcardC ⟨S, hS⟩ = carrierEmb K C hcardC h1.choose :=
      Set.mem_singleton_iff.mp (h1.choose_spec ▸ Set.mem_singleton _)
    exact congrArg Subtype.val ((carrierEmb K C hcardC).injective hbe).symm

end TarskiUniverse

end Hstar.KappaDomain.KappaCard
