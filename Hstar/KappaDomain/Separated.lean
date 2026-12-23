module

public import Hstar.KappaDomain.Basic

/-!
# Kappa-separated families, characteristic functions, FORALL, EQ, EPS, and Quot

A family `A : Set K.Dom` is `κ`-separated if every `a ∈ A` admits a `< κ`-sized
witness `w ⊆ a` that is contained in no other element of `A`.

We prove:
1. `BOOL = {F, K}` is `κ`-separated with 1-element witnesses `wK` and `wF`.
2. **Extension theorem** (`extFun`): For ANY `κ`-separated family `A` (of any
   size) and ANY function `g : K.Dom → K.Dom`, there is a `κ`-continuous
   element `extFun` with `app extFun a = g a` for all `a ∈ A`.
   - Corollaries: characteristic function `chiFun` and equality test `eqOp`.
3. **`FORALL`** (`forallOp`): When `A` is `κ`-separated AND `#A < κ`, the
   universal quantifier `(A → Bool) → Bool` is `κ`-continuous and exact on all
   total predicates.
4. **`EPS`** (`epsOp`): When `A` is `κ`-separated, `#A < κ`, and `A.Nonempty`,
   extensional Hilbert choice `(A → Bool) → A` is `κ`-continuous, exact, and
   extensional on all total predicates.
5. **`Quot` via `EPS`**: `qmkOp A R` satisfies `Quot.sound`, `Quot.lift`, and
   `quotSet A R` remains `κ`-separated of size `< κ`.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal Ordinal

universe u

/-- A family `A ⊆ P(κ)` is `κ`-separated if every `a ∈ A` has a `< κ`-sized
witness `w ⊆ a` that distinguishes `a` from all other elements of `A`. -/
def IsKappaSep (K : KappaCard.{u}) (A : Set K.Dom) : Prop :=
  ∀ a ∈ A, ∃ w : K.Small, w.1 ⊆ a ∧ ∀ b ∈ A, w.1 ⊆ b → b = a

/-- Any subset of a `κ`-separated family is `κ`-separated. -/
lemma IsKappaSep.mono {K : KappaCard.{u}} {A B : Set K.Dom}
    (hB : K.IsKappaSep B) (hAB : A ⊆ B) : K.IsKappaSep A := by
  intro a ha
  obtain ⟨w, hwa, hsep⟩ := hB a (hAB ha)
  exact ⟨w, hwa, fun b hb hwb => hsep b (hAB hb) hwb⟩

/-- Every singleton `{a}` is `κ`-separated (with witness `∅`). -/
lemma isKappaSep_singleton (K : KappaCard.{u}) (a : K.Dom) : K.IsKappaSep {a} := by
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact ⟨K.emptySmall, Set.empty_subset _, fun b hb _ => Set.mem_singleton_iff.mp hb⟩

/-- The empty family is `κ`-separated. -/
lemma isKappaSep_empty (K : KappaCard.{u}) : K.IsKappaSep ∅ := by
  intro _ h
  exact False.elim h

/-- A `κ`-separated family is an antichain under `⊆`. -/
lemma IsKappaSep.antichain {K : KappaCard.{u}} {A : Set K.Dom} (hA : K.IsKappaSep A)
    {a b : K.Dom} (ha : a ∈ A) (hb : b ∈ A) (hab : a ⊆ b) : a = b := by
  obtain ⟨w, hwa, hsep⟩ := hA a ha
  exact (hsep b hb (hwa.trans hab)).symm

/-! ### 1-element witnesses for `BOOL = {F, K}` -/

/-- The canonical base element `0 : K.Base`. -/
noncomputable def baseZero (K : KappaCard.{u}) : K.Base :=
  Classical.choice (by
    rw [← Cardinal.mk_ne_zero_iff, K.mk_base]
    exact K.pos.ne')

/-- 1-element witness `code ({0}, code (∅, 0))` for `K` in `{F, K}`. -/
noncomputable def witKAtom (K : KappaCard.{u}) : K.Base :=
  K.code (⟨{K.baseZero}, K.small_singleton K.baseZero⟩, K.code (K.emptySmall, K.baseZero))

/-- 1-element witness `code (∅, code ({0}, 0))` for `F` in `{F, K}`. -/
noncomputable def witFAtom (K : KappaCard.{u}) : K.Base :=
  K.code (K.emptySmall, K.code (⟨{K.baseZero}, K.small_singleton K.baseZero⟩, K.baseZero))

lemma witKAtom_mem_combK (K : KappaCard.{u}) : K.witKAtom ∈ K.combK := by
  simp [witKAtom, combK, K.mem_lam_code]

lemma witKAtom_not_mem_combF (K : KappaCard.{u}) : K.witKAtom ∉ K.combF := by
  simp [witKAtom, combF, emptySmall, K.mem_lam_code]

lemma witFAtom_mem_combF (K : KappaCard.{u}) : K.witFAtom ∈ K.combF := by
  simp [witFAtom, combF, K.mem_lam_code]

lemma witFAtom_not_mem_combK (K : KappaCard.{u}) : K.witFAtom ∉ K.combK := by
  simp [witFAtom, combK, emptySmall, K.mem_lam_code]

lemma combK_ne_combF (K : KappaCard.{u}) : K.combK ≠ K.combF :=
  fun h => K.witKAtom_not_mem_combF (h ▸ K.witKAtom_mem_combK)

/-- Flat Booleans `{F, K}` in `P(κ)`. -/
def boolSet (K : KappaCard.{u}) : Set K.Dom := {K.combF, K.combK}

/-- `{F, K}` is `κ`-separated with 1-element witnesses. -/
theorem isKappaSep_boolSet (K : KappaCard.{u}) : K.IsKappaSep K.boolSet := by
  intro a ha
  rcases ha with rfl | rfl
  · refine ⟨⟨{K.witFAtom}, K.small_singleton _⟩,
      Set.singleton_subset_iff.mpr K.witFAtom_mem_combF, ?_⟩
    intro b hb hsub
    rcases hb with rfl | rfl
    · rfl
    · exact absurd (hsub (Set.mem_singleton _)) K.witFAtom_not_mem_combK
  · refine ⟨⟨{K.witKAtom}, K.small_singleton _⟩,
      Set.singleton_subset_iff.mpr K.witKAtom_mem_combK, ?_⟩
    intro b hb hsub
    rcases hb with rfl | rfl
    · exact absurd (hsub (Set.mem_singleton _)) K.witKAtom_not_mem_combF
    · rfl

lemma card_boolSet (K : KappaCard.{u}) : #(K.boolSet) < K.κ := by
  have h : #(K.boolSet) ≤ 2 := by
    have h1 : K.boolSet = {K.combF} ∪ {K.combK} := rfl
    rw [h1]
    calc
      #({K.combF} ∪ {K.combK} : Set K.Dom) ≤ #({K.combF} : Set K.Dom) + #({K.combK} : Set K.Dom) :=
        Cardinal.mk_union_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := one_add_one_eq_two
  exact h.trans_lt (by simpa using K.nat_lt 2)

/-! ### Extension theorem, characteristic functions, and `EQ` -/

/-- Chosen separating witness for `a ∈ A`. -/
noncomputable def sepWit (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (a : A) : K.Small :=
  Classical.choose (hA a.1 a.2)

lemma sepWit_sub (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A) (a : A) :
    (K.sepWit hA a).1 ⊆ a.1 :=
  (Classical.choose_spec (hA a.1 a.2)).1

lemma sepWit_unique (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A) (a : A)
    {b : K.Dom} (hb : b ∈ A) (hsub : (K.sepWit hA a).1 ⊆ b) : b = a.1 :=
  (Classical.choose_spec (hA a.1 a.2)).2 b hb hsub

/-- Indicator function `x ↦ if w ⊆ x then c else ∅` is `κ`-continuous for small `w`. -/
lemma isKappaCont_step (K : KappaCard.{u}) (w : K.Small) (c : K.Dom) :
    K.IsKappaCont (fun x => by classical exact if w.1 ⊆ x then c else ∅) := by
  classical
  intro x b
  constructor
  · intro hb
    dsimp only at hb
    split_ifs at hb with hwx
    · refine ⟨w, hwx, ?_⟩
      dsimp only
      split_ifs with h
      · exact hb
      · exact absurd Set.Subset.rfl h
    · exact False.elim hb
  · rintro ⟨e, hex, hbe⟩
    dsimp only at hbe ⊢
    split_ifs at hbe with hwe
    · split_ifs with hwx
      · exact hbe
      · exact absurd (hwe.trans hex) hwx
    · exact False.elim hbe

/-- Extension of an arbitrary function `g : K.Dom → K.Dom` on a `κ`-separated family `A`
to a `κ`-continuous element of `P(κ)`. -/
noncomputable def extFun (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (g : K.Dom → K.Dom) : K.Dom :=
  K.lam (fun x => ⋃ a : A, by classical exact if (K.sepWit hA a).1 ⊆ x then g a.1 else ∅)

lemma isKappaCont_extFun (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (g : K.Dom → K.Dom) :
    K.IsKappaCont (fun x => ⋃ a : A, by classical exact if (K.sepWit hA a).1 ⊆ x then g a.1 else ∅) :=
  K.isKappaCont_iUnion (fun a => K.isKappaCont_step (K.sepWit hA a) (g a.1))

theorem app_extFun_eq (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (g : K.Dom → K.Dom) (x : K.Dom) :
    K.app (K.extFun hA g) x =
      ⋃ a : A, by classical exact if (K.sepWit hA a).1 ⊆ x then g a.1 else ∅ :=
  K.app_lam (K.isKappaCont_extFun hA g) x

/-- Exact evaluation of `extFun` on every element of `A`. -/
theorem app_extFun (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (g : K.Dom → K.Dom) {a : K.Dom} (ha : a ∈ A) :
    K.app (K.extFun hA g) a = g a := by
  classical
  rw [K.app_extFun_eq hA g a]
  ext b
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a', hb⟩
    split_ifs at hb with hsub
    · have heq : a = a'.1 := K.sepWit_unique hA a' ha hsub
      rwa [heq]
    · exact False.elim hb
  · intro hb
    refine ⟨⟨a, ha⟩, ?_⟩
    split_ifs with hsub
    · exact hb
    · exact absurd (K.sepWit_sub hA ⟨a, ha⟩) hsub

/-- Characteristic function `χ_S` on a `κ`-separated family `A` returning `K` on `S`
and `F` on `A \ S`. -/
noncomputable def chiFun (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (S : Set K.Dom) : K.Dom :=
  K.extFun hA (fun a => by classical exact if a ∈ S then K.combK else K.combF)

theorem app_chiFun_mem (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    {S : Set K.Dom} {a : K.Dom} (ha : a ∈ A) (hS : a ∈ S) :
    K.app (K.chiFun hA S) a = K.combK := by
  rw [chiFun, K.app_extFun hA _ ha]
  simp [hS]

theorem app_chiFun_not_mem (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    {S : Set K.Dom} {a : K.Dom} (ha : a ∈ A) (hS : a ∉ S) :
    K.app (K.chiFun hA S) a = K.combF := by
  rw [chiFun, K.app_extFun hA _ ha]
  simp [hS]

/-- Typed equality combinator `EQ A` on any `κ`-separated family `A`. -/
noncomputable def eqOp (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A) : K.Dom :=
  K.extFun hA (fun a => K.chiFun hA {a})

theorem app_eqOp_self (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    {a : K.Dom} (ha : a ∈ A) :
    K.app (K.app (K.eqOp hA) a) a = K.combK := by
  rw [eqOp, K.app_extFun hA _ ha]
  exact K.app_chiFun_mem hA ha (Set.mem_singleton a)

theorem app_eqOp_ne (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    {a b : K.Dom} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    K.app (K.app (K.eqOp hA) a) b = K.combF := by
  rw [eqOp, K.app_extFun hA _ ha]
  exact K.app_chiFun_not_mem hA hb (by simp [hne.symm])

/-! ### `FORALL` and `EPS` for `< κ`-sized `κ`-separated families -/

/-- Helper: checking `∀ i : ι, atom ∈ app p (a i)` is `κ`-continuous in `p` when `#ι < κ`. -/
lemma isKappaCont_forall_mem_app (K : KappaCard.{u}) {ι : Type u} (hι : #ι < K.κ)
    (a : ι → K.Dom) (atom : K.Base) (c : K.Dom) :
    K.IsKappaCont (fun p => by
      classical exact if ∀ i : ι, atom ∈ K.app p (a i) then c else ∅) := by
  classical
  intro p b
  constructor
  · intro hb
    dsimp only at hb
    split_ifs at hb with hp
    · have hwit : ∀ i : ι, ∃ e : K.Small, e.1 ⊆ a i ∧ K.code (e, atom) ∈ p := hp
      choose e hesub hemem using hwit
      let d : Set K.Base := Set.range (fun i : ι => K.code (e i, atom))
      have hd : #d < K.κ := (Cardinal.mk_range_le).trans_lt hι
      have hdp : d ⊆ p := by
        rintro _ ⟨i, rfl⟩
        exact hemem i
      refine ⟨⟨d, hd⟩, hdp, ?_⟩
      dsimp only
      split_ifs with hcond
      · exact hb
      · exact absurd (fun i => ⟨e i, hesub i, ⟨i, rfl⟩⟩) hcond
    · exact False.elim hb
  · rintro ⟨d, hdp, hbd⟩
    dsimp only at hbd ⊢
    split_ifs at hbd with hd
    · split_ifs with hp
      · exact hbd
      · exact absurd (fun i => K.app_mono_left (a i) hdp (hd i)) hp
    · exact False.elim hbd

/-- Universal quantifier `FORALL A : (A → Bool) → Bool` for `#A < κ`. -/
noncomputable def forallOp (K : KappaCard.{u}) (A : Set K.Dom) : K.Dom :=
  K.lam (fun p => by
    classical
    exact (if ∀ a : A, K.witKAtom ∈ K.app p a.1 then K.combK else ∅) ∪
      (⋃ a : A, if K.witFAtom ∈ K.app p a.1 then K.combF else ∅))

lemma isKappaCont_forallOp (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ) :
    K.IsKappaCont (fun p => by
      classical
      exact (if ∀ a : A, K.witKAtom ∈ K.app p a.1 then K.combK else ∅) ∪
        (⋃ a : A, if K.witFAtom ∈ K.app p a.1 then K.combF else ∅)) := by
  classical
  refine K.isKappaCont_union ?_ ?_
  · exact K.isKappaCont_forall_mem_app hcard (fun a : A => a.1) K.witKAtom K.combK
  · refine K.isKappaCont_iUnion (fun a => ?_)
    have h1 : #(PUnit.{u + 1}) < K.κ := by simpa using K.nat_lt 1
    have h := K.isKappaCont_forall_mem_app h1 (fun _ : PUnit => a.1) K.witFAtom K.combF
    simpa using h

/-- `FORALL A p = K` when `∀ a ∈ A, app p a = K`. -/
theorem app_forallOp_true (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ)
    {p : K.Dom} (hp : ∀ a ∈ A, K.app p a = K.combK) :
    K.app (K.forallOp A) p = K.combK := by
  classical
  rw [forallOp, K.app_lam (K.isKappaCont_forallOp hcard)]
  have hall : ∀ a : A, K.witKAtom ∈ K.app p a.1 := fun a => by
    rw [hp a.1 a.2]; exact K.witKAtom_mem_combK
  have hno : ∀ a : A, K.witFAtom ∉ K.app p a.1 := fun a => by
    rw [hp a.1 a.2]; exact K.witFAtom_not_mem_combK
  simp [hall, hno]

/-- `FORALL A p = F` when `p` is total on `A` and `∃ a ∈ A, app p a = F`. -/
theorem app_forallOp_false (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ)
    {p : K.Dom} {a₀ : K.Dom} (ha₀ : a₀ ∈ A) (hp₀ : K.app p a₀ = K.combF) :
    K.app (K.forallOp A) p = K.combF := by
  classical
  rw [forallOp, K.app_lam (K.isKappaCont_forallOp hcard)]
  have hnotall : ¬ ∀ a : A, K.witKAtom ∈ K.app p a.1 := by
    intro h
    have := h ⟨a₀, ha₀⟩
    rw [hp₀] at this
    exact K.witKAtom_not_mem_combF this
  simp only [hnotall, ↓reduceIte, Set.empty_union]
  ext b
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha⟩
    by_cases hfa : K.witFAtom ∈ K.app p a.1
    · simpa [hfa] using ha
    · simp [hfa] at ha
  · intro hb
    refine ⟨⟨a₀, ha₀⟩, ?_⟩
    simp [hp₀, K.witFAtom_mem_combF, hb]

/-! ### Extensional Hilbert choice `EPS A` -/

/-- Helper: conjunction of a `< κ`-sized universal check and a single check is `κ`-continuous. -/
lemma isKappaCont_least_branch (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ)
    (r : A → A → Prop) (a : A) :
    K.IsKappaCont (fun p => by
      classical
      exact if K.witKAtom ∈ K.app p a.1 ∧ ∀ b : A, r b a → K.witFAtom ∈ K.app p b.1
        then a.1 else ∅) := by
  classical
  intro p x
  constructor
  · intro hx
    dsimp only at hx
    split_ifs at hx with hp
    · obtain ⟨e₀, he₀sub, he₀mem⟩ := hp.1
      have hwit : ∀ b : { b : A // r b a }, ∃ e : K.Small, e.1 ⊆ b.1.1 ∧ K.code (e, K.witFAtom) ∈ p :=
        fun b => hp.2 b.1 b.2
      choose e hesub hemem using hwit
      let d : Set K.Base := {K.code (e₀, K.witKAtom)} ∪
        Set.range (fun b : { b : A // r b a } => K.code (e b, K.witFAtom))
      have hsubcard : #{ b : A // r b a } < K.κ :=
        (Cardinal.mk_subtype_le _).trans_lt hcard
      have hd : #d < K.κ :=
        K.small_union (K.small_singleton _) (Cardinal.mk_range_le.trans_lt hsubcard)
      have hdp : d ⊆ p := by
        refine Set.union_subset (Set.singleton_subset_iff.mpr he₀mem) ?_
        rintro _ ⟨b, rfl⟩
        exact hemem b
      refine ⟨⟨d, hd⟩, hdp, ?_⟩
      dsimp only
      split_ifs with hcond
      · exact hx
      · exact absurd ⟨⟨e₀, he₀sub, Set.mem_union_left _ (Set.mem_singleton _)⟩,
          fun b hba => ⟨e ⟨b, hba⟩, hesub ⟨b, hba⟩, Set.mem_union_right _ ⟨⟨b, hba⟩, rfl⟩⟩⟩ hcond
    · exact False.elim hx
  · rintro ⟨d, hdp, hxd⟩
    dsimp only at hxd ⊢
    split_ifs at hxd with hd
    · split_ifs with hp
      · exact hxd
      · exact absurd ⟨K.app_mono_left a.1 hdp hd.1,
          fun b hba => K.app_mono_left b.1 hdp (hd.2 b hba)⟩ hp
    · exact False.elim hxd

/-- Extensional Hilbert choice `EPS A : (A → Bool) → A` returning the least `a ∈ A`
(under `WellOrderingRel`) with `app p a = K`, or `a₀` if none exists. -/
noncomputable def epsOp (K : KappaCard.{u}) (A : Set K.Dom) (a₀ : K.Dom) : K.Dom :=
  K.lam (fun p => by
    classical
    exact (⋃ a : A,
      if K.witKAtom ∈ K.app p a.1 ∧
          ∀ b : A, WellOrderingRel b a → K.witFAtom ∈ K.app p b.1
      then a.1 else ∅) ∪
      (if ∀ b : A, K.witFAtom ∈ K.app p b.1 then a₀ else ∅))

lemma isKappaCont_epsOp (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ) (a₀ : K.Dom) :
    K.IsKappaCont (fun p => by
      classical
      exact (⋃ a : A,
        if K.witKAtom ∈ K.app p a.1 ∧
            ∀ b : A, WellOrderingRel b a → K.witFAtom ∈ K.app p b.1
        then a.1 else ∅) ∪
        (if ∀ b : A, K.witFAtom ∈ K.app p b.1 then a₀ else ∅)) := by
  classical
  exact K.isKappaCont_union
    (K.isKappaCont_iUnion (fun a => K.isKappaCont_least_branch hcard WellOrderingRel a))
    (K.isKappaCont_forall_mem_app hcard (fun b : A => b.1) K.witFAtom a₀)

/-- If `p` is total on `A` and `∃ a ∈ A, app p a = K`, then `EPS A p` returns the
unique `WellOrderingRel`-least such `a ∈ A`. -/
theorem app_epsOp_exists (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ)
    (a₀ : K.Dom) {p : K.Dom}
    (htot : ∀ a ∈ A, K.app p a = K.combK ∨ K.app p a = K.combF)
    (hex : ∃ a : A, K.app p a.1 = K.combK) :
    let aStar := WellFounded.min (WellOrderingRel.isWellOrder (α := A)).wf
      { a : A | K.app p a.1 = K.combK } hex
    K.app (K.epsOp A a₀) p = aStar.1 := by
  classical
  intro aStar
  have hmem : K.app p aStar.1 = K.combK :=
    WellFounded.min_mem (WellOrderingRel.isWellOrder (α := A)).wf _ hex
  have hmin : ∀ b : A, WellOrderingRel b aStar → K.app p b.1 = K.combF := by
    intro b hba
    rcases htot b.1 b.2 with hbK | hbF
    · exact absurd hba
        (WellFounded.not_lt_min (WellOrderingRel.isWellOrder (α := A)).wf _ hbK)
    · exact hbF
  rw [epsOp, K.app_lam (K.isKappaCont_epsOp hcard a₀)]
  have hnotAllF : ¬ ∀ b : A, K.witFAtom ∈ K.app p b.1 := by
    intro h
    have := h aStar
    rw [hmem] at this
    exact K.witFAtom_not_mem_combK this
  have hite : (if ∀ b : A, K.witFAtom ∈ K.app p b.1 then a₀ else ∅) = ∅ := by
    split_ifs
    rfl
  rw [hite, Set.union_empty]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha⟩
    split_ifs at ha with hcond
    · have haeq : a = aStar := by
        rcases trichotomous_of WellOrderingRel a aStar with hlt | heq | hgt
        · have hF := hmin a hlt
          rw [hF] at hcond
          exact absurd hcond.1 K.witKAtom_not_mem_combF
        · exact heq
        · have hF := hcond.2 aStar hgt
          rw [hmem] at hF
          exact absurd hF K.witFAtom_not_mem_combK
      rwa [← haeq]
    · exact False.elim ha
  · intro hx
    refine ⟨aStar, ?_⟩
    split_ifs with hcond
    · exact hx
    · exact absurd ⟨by rw [hmem]; exact K.witKAtom_mem_combK,
        fun b hba => by rw [hmin b hba]; exact K.witFAtom_mem_combF⟩ hcond

/-- When `∀ a ∈ A, app p a = F`, `EPS A p = a₀`. -/
theorem app_epsOp_none (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ)
    (a₀ : K.Dom) {p : K.Dom} (hall : ∀ a ∈ A, K.app p a = K.combF) :
    K.app (K.epsOp A a₀) p = a₀ := by
  classical
  rw [epsOp, K.app_lam (K.isKappaCont_epsOp hcard a₀)]
  have hnoK : ∀ a : A, K.witKAtom ∉ K.app p a.1 := fun a => by
    rw [hall a.1 a.2]; exact K.witKAtom_not_mem_combF
  have hallF : ∀ b : A, K.witFAtom ∈ K.app p b.1 := fun b => by
    rw [hall b.1 b.2]; exact K.witFAtom_mem_combF
  simp [hnoK, hallF]

/-- `EPS A` is extensional on total predicates over `A`. -/
theorem app_epsOp_ext (K : KappaCard.{u}) {A : Set K.Dom} (hcard : #A < K.κ)
    (a₀ : K.Dom) {p q : K.Dom}
    (hp : ∀ a ∈ A, K.app p a = K.combK ∨ K.app p a = K.combF)
    (heq : ∀ a ∈ A, K.app p a = K.app q a) :
    K.app (K.epsOp A a₀) p = K.app (K.epsOp A a₀) q := by
  have hq : ∀ a ∈ A, K.app q a = K.combK ∨ K.app q a = K.combF :=
    fun a ha => (heq a ha) ▸ hp a ha
  by_cases hex : ∃ a : A, K.app p a.1 = K.combK
  · have hexq : ∃ a : A, K.app q a.1 = K.combK := by
      obtain ⟨a, ha⟩ := hex
      exact ⟨a, (heq a.1 a.2).symm.trans ha⟩
    rw [K.app_epsOp_exists hcard a₀ hp hex, K.app_epsOp_exists hcard a₀ hq hexq]
    have hset : { a : A | K.app p a.1 = K.combK } = { a : A | K.app q a.1 = K.combK } := by
      ext a
      simp [heq a.1 a.2]
    congr 1
    simp [hset]
  · push Not at hex
    have hallp : ∀ a ∈ A, K.app p a = K.combF := fun a ha =>
      (hp a ha).resolve_left (hex ⟨a, ha⟩)
    have hallq : ∀ a ∈ A, K.app q a = K.combF := fun a ha =>
      (heq a ha).symm.trans (hallp a ha)
    rw [K.app_epsOp_none hcard a₀ hallp, K.app_epsOp_none hcard a₀ hallq]

/-! ### Quotients via `EPS` -/

/-- Quotient projection `QMK A R x := EPS A (χ_{EqvGen R x})` for a `κ`-separated
family `A` with `#A < κ`. -/
noncomputable def qmkOp (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (R : K.Dom → K.Dom → Prop) : K.Dom :=
  K.extFun hA (fun x =>
    K.app (K.epsOp A x) (K.chiFun hA { y | Relation.EqvGen R x y }))

/-- Quotient carrier `Quot A R := { x ∈ A | QMK A R x = x }`. -/
def quotSet (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (R : K.Dom → K.Dom → Prop) : Set K.Dom :=
  { x ∈ A | K.app (K.qmkOp hA R) x = x }

lemma app_qmkOp_mem_and_eqv (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (hcard : #A < K.κ) (R : K.Dom → K.Dom → Prop) {x : K.Dom} (hx : x ∈ A) :
    K.app (K.qmkOp hA R) x ∈ A ∧ Relation.EqvGen R x (K.app (K.qmkOp hA R) x) := by
  rw [qmkOp, K.app_extFun hA _ hx]
  have htot : ∀ a ∈ A,
      K.app (K.chiFun hA { y | Relation.EqvGen R x y }) a = K.combK ∨
      K.app (K.chiFun hA { y | Relation.EqvGen R x y }) a = K.combF := by
    intro a ha
    by_cases h : Relation.EqvGen R x a
    · exact Or.inl (K.app_chiFun_mem hA ha h)
    · exact Or.inr (K.app_chiFun_not_mem hA ha h)
  have hex : ∃ a : A, K.app (K.chiFun hA { y | Relation.EqvGen R x y }) a.1 = K.combK :=
    ⟨⟨x, hx⟩, K.app_chiFun_mem hA hx (Relation.EqvGen.refl x)⟩
  rw [K.app_epsOp_exists hcard x htot hex]
  have hmem := WellFounded.min_mem (WellOrderingRel.isWellOrder (α := A)).wf _ hex
  refine ⟨(WellFounded.min (WellOrderingRel.isWellOrder (α := A)).wf _ hex).2, ?_⟩
  by_contra hnot
  have hF := K.app_chiFun_not_mem hA
    (WellFounded.min (WellOrderingRel.isWellOrder (α := A)).wf _ hex).2 hnot
  exact K.combK_ne_combF (hmem.symm.trans hF)

/-- `Quot.sound`: related elements map to the exact same canonical representative. -/
theorem quot_sound (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (hcard : #A < K.κ) (R : K.Dom → K.Dom → Prop) {x y : K.Dom}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : R x y) :
    K.app (K.qmkOp hA R) x = K.app (K.qmkOp hA R) y := by
  rw [qmkOp, K.app_extFun hA _ hx, K.app_extFun hA _ hy]
  have hset : { z | Relation.EqvGen R x z } = { z | Relation.EqvGen R y z } := by
    ext z
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy)) h,
      fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hxy) h⟩
  have htotx : ∀ a ∈ A,
      K.app (K.chiFun hA { z | Relation.EqvGen R x z }) a = K.combK ∨
      K.app (K.chiFun hA { z | Relation.EqvGen R x z }) a = K.combF := by
    intro a ha
    by_cases h : Relation.EqvGen R x a
    · exact Or.inl (K.app_chiFun_mem hA ha h)
    · exact Or.inr (K.app_chiFun_not_mem hA ha h)
  have hexx : ∃ a : A, K.app (K.chiFun hA { z | Relation.EqvGen R x z }) a.1 = K.combK :=
    ⟨⟨x, hx⟩, K.app_chiFun_mem hA hx (Relation.EqvGen.refl x)⟩
  rw [hset] at htotx hexx ⊢
  rw [K.app_epsOp_exists hcard x htotx hexx, K.app_epsOp_exists hcard y htotx hexx]

/-- `Quot.lift`: any `R`-respecting function `f` satisfies `f (QMK A R x) = f x`. -/
theorem quot_lift (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (hcard : #A < K.κ) (R : K.Dom → K.Dom → Prop) (f : K.Dom → K.Dom)
    (hf : ∀ a b, R a b → f a = f b) {x : K.Dom} (hx : x ∈ A) :
    f (K.app (K.qmkOp hA R) x) = f x := by
  have heqv := (K.app_qmkOp_mem_and_eqv hA hcard R hx).2
  clear hx
  generalize K.app (K.qmkOp hA R) x = y at heqv ⊢
  symm
  induction heqv with
  | rel a b hab => exact hf a b hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `Quot A R` remains `κ`-separated. -/
theorem isKappaSep_quotSet (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (R : K.Dom → K.Dom → Prop) : K.IsKappaSep (K.quotSet hA R) :=
  hA.mono (fun _ h => h.1)

/-- `#(Quot A R) < κ`. -/
theorem card_quotSet (K : KappaCard.{u}) {A : Set K.Dom} (hA : K.IsKappaSep A)
    (hcard : #A < K.κ) (R : K.Dom → K.Dom → Prop) : #(K.quotSet hA R) < K.κ :=
  (Cardinal.mk_le_mk_of_subset (fun _ h => h.1)).trans_lt hcard

end Hstar.KappaDomain.KappaCard
