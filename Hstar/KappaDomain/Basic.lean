module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Scott's P(kappa) domain for a regular strong limit cardinal

Given a regular strong limit cardinal `kappa` (for example `aleph_0`, or any
strongly inaccessible cardinal `kappa.IsInaccessible`, including
`Cardinal.univ`), we construct Scott's graph model `P(kappa)` over
`Base kappa := kappa.ord.ToType`.

Key features:
- `P(kappa) = Set (Base kappa)` is a `CompleteLattice` with `BOT = ∅`,
  `TOP = Set.univ`, and join `J = (· ∪ ·)`.
- `code : Small (Base kappa) × Base kappa ≃ Base kappa` is a bijection that is
  strictly increasing over the support (`∀ x ∈ e.1, x < code (e, b)`).
- Exact beta-reduction `app (lam Φ) X = Φ X` for every `kappa`-continuous `Φ`.
- Exact SKJ combinator equations and `app Y f = OrderHom.lfp (app f)`,
  including `app Y I = ∅`.
-/

@[expose] public section

namespace Hstar.KappaDomain

open Cardinal Ordinal

universe u

/-- A regular strong limit cardinal packaged with its hypotheses.
Both `ℵ₀` and any strongly inaccessible cardinal satisfy this. -/
structure KappaCard where
  /-- The underlying cardinal. -/
  κ : Cardinal.{u}
  /-- Regularity (`ℵ₀ ≤ κ` and `κ ≤ cof κ.ord`). -/
  isRegular : κ.IsRegular
  /-- Strong limit (`κ ≠ 0` and `∀ c < κ, 2 ^ c < κ`). -/
  isStrongLimit : κ.IsStrongLimit

namespace KappaCard

/-- Construct a `KappaCard` from a strongly inaccessible cardinal. -/
def ofInaccessible {κ : Cardinal.{u}} (h : κ.IsInaccessible) : KappaCard.{u} where
  κ := κ
  isRegular := h.isRegular
  isStrongLimit := h.isStrongLimit

/-- `ℵ₀` is a `KappaCard` (giving Scott's classical `P(ω)`). -/
def aleph0 : KappaCard.{u} where
  κ := ℵ₀
  isRegular := isRegular_aleph0
  isStrongLimit := isStrongLimit_aleph0

/-- Every Lean universe `Type u` gives an inaccessible `KappaCard` in `u + 1`. -/
def univCard : KappaCard.{u + 1} :=
  ofInaccessible IsInaccessible.univ.{u, u + 1}

/-- The well-ordered base type of order type `κ.ord`. -/
abbrev Base (K : KappaCard.{u}) : Type u := K.κ.ord.ToType

lemma mk_base (K : KappaCard.{u}) : #(K.Base) = K.κ := by
  simp [Base]

lemma aleph0_le (K : KappaCard.{u}) : ℵ₀ ≤ K.κ :=
  K.isRegular.aleph0_le

lemma pos (K : KappaCard.{u}) : 0 < K.κ :=
  K.isRegular.pos

lemma nat_lt (K : KappaCard.{u}) (n : ℕ) : (n : Cardinal.{u}) < K.κ :=
  K.isRegular.nat_lt n

lemma cof_ord (K : KappaCard.{u}) : K.κ.ord.cof = K.κ :=
  K.isRegular.cof_ord

lemma two_power_lt (K : KappaCard.{u}) {c : Cardinal.{u}} (hc : c < K.κ) : 2 ^ c < K.κ :=
  K.isStrongLimit.isStrongPrelimit hc

lemma card_Iio_lt (K : KappaCard.{u}) (a : K.Base) : #{x : K.Base | x < a} < K.κ := by
  have h : typein (· < · : K.Base → K.Base → Prop) a < K.κ.ord := by
    simpa using typein_lt_type (· < · : K.Base → K.Base → Prop) a
  rw [Cardinal.lt_ord, Ordinal.card_typein] at h
  exact (Cardinal.mk_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))).trans_lt h

/-- The type of `< κ`-sized subsets of `K.Base`. -/
abbrev Small (K : KappaCard.{u}) : Type u := { e : Set K.Base // #e < K.κ }

lemma small_empty (K : KappaCard.{u}) : (#(∅ : Set K.Base)) < K.κ := by
  simpa using K.pos

lemma small_singleton (K : KappaCard.{u}) (a : K.Base) : (#({a} : Set K.Base)) < K.κ := by
  simpa using K.nat_lt 1

lemma small_union (K : KappaCard.{u}) {s t : Set K.Base} (hs : #s < K.κ) (ht : #t < K.κ) :
    #(s ∪ t : Set K.Base) < K.κ := by
  calc
    #(s ∪ t : Set K.Base) ≤ #s + #t := Cardinal.mk_union_le s t
    _ < K.κ := Cardinal.add_lt_of_lt K.aleph0_le hs ht

lemma small_iUnion (K : KappaCard.{u}) {ι : Type u} {t : ι → Set K.Base}
    (hι : #ι < K.κ) (ht : ∀ i, #(t i) < K.κ) : #(⋃ i, t i) < K.κ :=
  (Cardinal.card_iUnion_lt_iff_forall_of_isRegular K.isRegular hι).mpr ht

lemma small_subset (K : KappaCard.{u}) {s t : Set K.Base} (hst : s ⊆ t) (ht : #t < K.κ) :
    #s < K.κ :=
  (Cardinal.mk_le_mk_of_subset hst).trans_lt ht

/-- Every `< κ`-sized subset of `K.Base` is strictly bounded above in `K.Base`. -/
lemma exists_strict_upper_bound (K : KappaCard.{u}) (e : K.Small) :
    ∃ b : K.Base, ∀ x ∈ e.1, x < b := by
  let f : e.1 → Ordinal.{u} := fun x => typein (· < · : K.Base → K.Base → Prop) x.1 + 1
  have hlim : Order.IsSuccLimit K.κ.ord := Cardinal.isSuccLimit_ord K.aleph0_le
  have hf : ∀ x : e.1, f x < K.κ.ord := fun x =>
    hlim.succ_lt (by simpa using typein_lt_type (· < · : K.Base → K.Base → Prop) x.1)
  have hsup : ⨆ x : e.1, f x < K.κ.ord := by
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [K.cof_ord]
      exact e.2
    · exact hf
  have hsup' : ⨆ x : e.1, f x < Ordinal.type (· < · : K.Base → K.Base → Prop) := by
    simpa using hsup
  obtain ⟨b, hb⟩ := Ordinal.typein_surj (· < · : K.Base → K.Base → Prop) hsup'
  refine ⟨b, fun x hx => ?_⟩
  rw [← Ordinal.typein_lt_typein (· < · : K.Base → K.Base → Prop), hb]
  exact lt_of_lt_of_le (Order.lt_succ _) (Ordinal.le_iSup f ⟨x, hx⟩)

lemma mk_small (K : KappaCard.{u}) : #(K.Small) = K.κ := by
  have h1 : #{ s : Set K.Base // #s < K.κ.ord.cof } = #(K.Base) := by
    have hpre : IsStrongPrelimit #(K.Base) := by
      rw [K.mk_base]
      exact K.isStrongLimit.isStrongPrelimit
    have h := Cardinal.mk_subset_mk_lt_cof hpre
    simpa [K.mk_base] using h
  simpa [Small, K.cof_ord, K.mk_base] using h1

lemma mk_small_prod_base (K : KappaCard.{u}) : #(K.Small × K.Base) = K.κ := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, K.mk_small, K.mk_base,
    Cardinal.mul_eq_self K.aleph0_le]

/-- A raw bijection `K.Small × K.Base ≃ K.Base`. -/
noncomputable def rawCode (K : KappaCard.{u}) : K.Small × K.Base ≃ K.Base :=
  Classical.choice (Cardinal.eq.mp (K.mk_small_prod_base.trans K.mk_base.symm))

/-- The least strict upper bound of a small set in `K.Base`. -/
noncomputable def supPlus (K : KappaCard.{u}) (e : K.Small) : K.Base :=
  WellFounded.min wellFounded_lt { b : K.Base | ∀ x ∈ e.1, x < b } (K.exists_strict_upper_bound e)

lemma lt_supPlus (K : KappaCard.{u}) (e : K.Small) {x : K.Base} (hx : x ∈ e.1) :
    x < K.supPlus e :=
  WellFounded.min_mem wellFounded_lt _ (K.exists_strict_upper_bound e) x hx

lemma supPlus_le (K : KappaCard.{u}) (e : K.Small) {b : K.Base} (hb : ∀ x ∈ e.1, x < b) :
    K.supPlus e ≤ b :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt { b : K.Base | ∀ x ∈ e.1, x < b } hb)

/-- The well-order key on `K.Small × K.Base`: `(max (supPlus e) b, rawCode (e, b))`. -/
noncomputable def codeKey (K : KappaCard.{u}) (p : K.Small × K.Base) :
    K.Base ×ₗ K.Base :=
  toLex (max (K.supPlus p.1) p.2, K.rawCode p)

lemma codeKey_injective (K : KappaCard.{u}) : Function.Injective K.codeKey := by
  intro p q h
  have h2 : K.rawCode p = K.rawCode q := by
    have := congrArg (fun z => (ofLex z).2) h
    simpa [codeKey] using this
  exact K.rawCode.injective h2

/-- The strict well-order on `K.Small × K.Base` pulled back from `codeKey`. -/
def codeRel (K : KappaCard.{u}) (p q : K.Small × K.Base) : Prop :=
  K.codeKey p < K.codeKey q

instance codeRel_isTrans (K : KappaCard.{u}) : IsTrans (K.Small × K.Base) K.codeRel :=
  ⟨fun _ _ _ h1 h2 => lt_trans h1 h2⟩

instance codeRel_isWellOrder (K : KappaCard.{u}) : IsWellOrder (K.Small × K.Base) K.codeRel where
  trichotomous p q h1 h2 := by
    rcases lt_trichotomy (K.codeKey p) (K.codeKey q) with h | h | h
    · exact absurd h h1
    · exact K.codeKey_injective h
    · exact absurd h h2
  wf := InvImage.wf K.codeKey wellFounded_lt

lemma card_codeRel_pred_lt (K : KappaCard.{u}) (p : K.Small × K.Base) :
    #{ q : K.Small × K.Base | K.codeRel q p } < K.κ := by
  let m : K.Base := max (K.supPlus p.1) p.2
  let S : Set K.Base := { x : K.Base | x < m }
  let T : Set K.Base := { x : K.Base | x ≤ m }
  have hS : #S < K.κ := K.card_Iio_lt m
  have hT : #T < K.κ := by
    have hTeq : T = S ∪ {m} := by
      ext x
      simp only [S, T, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, le_iff_lt_or_eq]
    rw [hTeq]
    exact K.small_union hS (K.small_singleton m)
  have hsub : { q : K.Small × K.Base | K.codeRel q p } ⊆
      { q : K.Small × K.Base | q.1.1 ⊆ S ∧ q.2 ∈ T } := by
    intro q hq
    have hle : max (K.supPlus q.1) q.2 ≤ m := by
      rcases Prod.Lex.lt_iff.mp hq with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    refine ⟨fun x hx => ?_, le_trans (le_max_right _ _) hle⟩
    exact lt_of_lt_of_le (K.lt_supPlus q.1 hx) (le_trans (le_max_left _ _) hle)
  refine (Cardinal.mk_le_mk_of_subset hsub).trans_lt ?_
  let f : { q : K.Small × K.Base // q.1.1 ⊆ S ∧ q.2 ∈ T } → (𝒫 S) × T :=
    fun ⟨q, hq⟩ => (⟨q.1.1, hq.1⟩, ⟨q.2, hq.2⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨e1, _⟩, b1⟩, _⟩ ⟨⟨⟨e2, _⟩, b2⟩, _⟩ h
    have h1 : e1 = e2 := congrArg (fun p => p.1.1) h
    have h2 : b1 = b2 := congrArg (fun p => p.2.1) h
    subst h1
    subst h2
    rfl
  calc
    #{ q : K.Small × K.Base | q.1.1 ⊆ S ∧ q.2 ∈ T }
      ≤ #((𝒫 S) × T) := Cardinal.mk_le_of_injective hf
    _ = 2 ^ #S * #T := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_powerset]
    _ < K.κ := Cardinal.mul_lt_of_lt K.aleph0_le (K.two_power_lt hS) hT

lemma type_codeRel (K : KappaCard.{u}) : Ordinal.type K.codeRel = K.κ.ord := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    obtain ⟨p, hp⟩ := Ordinal.typein_surj K.codeRel h
    have hcard : (Ordinal.typein K.codeRel p).card =
        #{ q : K.Small × K.Base | K.codeRel q p } := by
      rw [Ordinal.card_typein]
      exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
    have hlt := K.card_codeRel_pred_lt p
    rw [← hcard, hp, Cardinal.card_ord] at hlt
    exact lt_irrefl K.κ hlt
  · rw [Cardinal.ord_le, Ordinal.card_type, K.mk_small_prod_base]

/-- The strictly-increasing coding bijection `K.Small × K.Base ≃ K.Base`. -/
noncomputable def codeIso (K : KappaCard.{u}) : K.codeRel ≃r (· < · : K.Base → K.Base → Prop) :=
  Classical.choice (Ordinal.type_eq.mp (K.type_codeRel.trans (Ordinal.type_toType K.κ.ord).symm))

/-- Coding bijection `K.Small × K.Base ≃ K.Base`. -/
noncomputable def code (K : KappaCard.{u}) : K.Small × K.Base ≃ K.Base :=
  K.codeIso.toEquiv

lemma code_lt_iff (K : KappaCard.{u}) (p q : K.Small × K.Base) :
    K.code p < K.code q ↔ K.codeRel p q :=
  K.codeIso.map_rel_iff

/-- The empty small subset of `K.Base`. -/
def emptySmall (K : KappaCard.{u}) : K.Small :=
  ⟨∅, K.small_empty⟩

lemma supPlus_empty_le (K : KappaCard.{u}) (b : K.Base) : K.supPlus K.emptySmall ≤ b :=
  K.supPlus_le K.emptySmall (by simp [emptySmall])

lemma le_code_empty (K : KappaCard.{u}) (b : K.Base) : b ≤ K.code (K.emptySmall, b) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_contra hlt
    have hlt' : K.code (K.emptySmall, b) < b := not_le.mp hlt
    have hmono : ∀ c < b, K.code (K.emptySmall, c) < K.code (K.emptySmall, b) := by
      intro c hc
      rw [K.code_lt_iff]
      apply Prod.Lex.left
      simp only [max_eq_right (K.supPlus_empty_le c), max_eq_right (K.supPlus_empty_le b)]
      exact hc
    have hstep := hmono (K.code (K.emptySmall, b)) hlt'
    have hle := ih (K.code (K.emptySmall, b)) hlt'
    exact not_lt_of_ge hle hstep

/-- Every element of the support `e` is strictly less than `K.code (e, b)`. -/
lemma lt_code (K : KappaCard.{u}) (e : K.Small) (b : K.Base) {x : K.Base} (hx : x ∈ e.1) :
    x < K.code (e, b) := by
  have h1 : x ≤ K.code (K.emptySmall, x) := K.le_code_empty x
  have h2 : K.code (K.emptySmall, x) < K.code (e, b) := by
    rw [K.code_lt_iff]
    apply Prod.Lex.left
    rw [max_eq_right (K.supPlus_empty_le x)]
    exact lt_of_lt_of_le (K.lt_supPlus e hx) (le_max_left _ _)
  exact lt_of_le_of_lt h1 h2

/-! ### Scott's graph model `P(κ)` -/

/-- The carrier of Scott's `P(κ)` domain (`Set K.Base`, inheriting `CompleteLattice`). -/
abbrev Dom (K : KappaCard.{u}) : Type u := Set K.Base

/-- Graph-model application in `P(κ)`. -/
def app (K : KappaCard.{u}) (f x : K.Dom) : K.Dom :=
  { b | ∃ e : K.Small, e.1 ⊆ x ∧ K.code (e, b) ∈ f }

/-- Graph-model abstraction in `P(κ)`. -/
def lam (K : KappaCard.{u}) (Φ : K.Dom → K.Dom) : K.Dom :=
  { g | (K.code.symm g).2 ∈ Φ (K.code.symm g).1.1 }

/-- A function `Φ : K.Dom → K.Dom` is `κ`-continuous iff every output element
is already witnessed on some `< κ`-sized subset of the input. -/
def IsKappaCont (K : KappaCard.{u}) (Φ : K.Dom → K.Dom) : Prop :=
  ∀ x b, b ∈ Φ x ↔ ∃ e : K.Small, e.1 ⊆ x ∧ b ∈ Φ e.1

lemma mem_lam_code (K : KappaCard.{u}) (Φ : K.Dom → K.Dom) (e : K.Small) (b : K.Base) :
    K.code (e, b) ∈ K.lam Φ ↔ b ∈ Φ e.1 := by
  simp [lam]

lemma IsKappaCont.mono {K : KappaCard.{u}} {Φ : K.Dom → K.Dom} (hΦ : K.IsKappaCont Φ) :
    Monotone Φ := by
  intro x y hxy b hb
  obtain ⟨e, hex, hbe⟩ := (hΦ x b).mp hb
  exact (hΦ y b).mpr ⟨e, hex.trans hxy, hbe⟩

/-- Exact beta-reduction for every `κ`-continuous function. -/
theorem app_lam (K : KappaCard.{u}) {Φ : K.Dom → K.Dom} (hΦ : K.IsKappaCont Φ) (x : K.Dom) :
    K.app (K.lam Φ) x = Φ x := by
  ext b
  simp only [app, Set.mem_ofPred_eq, K.mem_lam_code]
  exact (hΦ x b).symm

lemma app_mono_left (K : KappaCard.{u}) (x : K.Dom) : Monotone (fun f => K.app f x) := by
  intro f g hfg b ⟨e, hex, hfe⟩
  exact ⟨e, hex, hfg hfe⟩

lemma app_mono_right (K : KappaCard.{u}) (f : K.Dom) : Monotone (K.app f) := by
  intro x y hxy b ⟨e, hex, hfe⟩
  exact ⟨e, hex.trans hxy, hfe⟩

lemma app_mono (K : KappaCard.{u}) {f₁ f₂ x₁ x₂ : K.Dom} (hf : f₁ ⊆ f₂) (hx : x₁ ⊆ x₂) :
    K.app f₁ x₁ ⊆ K.app f₂ x₂ :=
  (K.app_mono_left x₁ hf).trans (K.app_mono_right f₂ hx)

lemma lam_mono (K : KappaCard.{u}) {Φ Ψ : K.Dom → K.Dom} (h : ∀ x, Φ x ⊆ Ψ x) :
    K.lam Φ ⊆ K.lam Ψ := by
  intro g hg
  exact h _ hg

lemma app_bot_left (K : KappaCard.{u}) (x : K.Dom) : K.app ∅ x = ∅ := by
  ext b
  simp [app]

lemma app_top_left (K : KappaCard.{u}) (x : K.Dom) : K.app Set.univ x = Set.univ := by
  ext b
  exact ⟨fun _ => trivial, fun _ => ⟨K.emptySmall, Set.empty_subset x, trivial⟩⟩

lemma lam_top (K : KappaCard.{u}) : K.lam (fun _ => Set.univ) = Set.univ := by
  ext g
  simp [lam]

lemma lam_bot (K : KappaCard.{u}) : K.lam (fun _ => ∅) = ∅ := by
  ext g
  simp [lam]

lemma app_union_left (K : KappaCard.{u}) (f g x : K.Dom) :
    K.app (f ∪ g) x = K.app f x ∪ K.app g x := by
  ext b
  simp only [app, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, hex, h | h⟩
    · exact Or.inl ⟨e, hex, h⟩
    · exact Or.inr ⟨e, hex, h⟩
  · rintro (⟨e, hex, h⟩ | ⟨e, hex, h⟩)
    · exact ⟨e, hex, Or.inl h⟩
    · exact ⟨e, hex, Or.inr h⟩

/-! ### Closure of `IsKappaCont` under standard constructors -/

lemma isKappaCont_id (K : KappaCard.{u}) : K.IsKappaCont id := by
  intro x b
  constructor
  · intro hb
    exact ⟨⟨{b}, K.small_singleton b⟩, Set.singleton_subset_iff.mpr hb, Set.mem_singleton b⟩
  · rintro ⟨e, hex, hbe⟩
    exact hex hbe

lemma isKappaCont_const (K : KappaCard.{u}) (c : K.Dom) : K.IsKappaCont (fun _ => c) := by
  intro x b
  constructor
  · intro hb
    exact ⟨K.emptySmall, Set.empty_subset x, hb⟩
  · rintro ⟨_, _, hb⟩
    exact hb

lemma isKappaCont_app_right (K : KappaCard.{u}) (f : K.Dom) : K.IsKappaCont (K.app f) := by
  intro x b
  constructor
  · rintro ⟨e, hex, hfe⟩
    exact ⟨e, hex, ⟨e, Set.Subset.rfl, hfe⟩⟩
  · rintro ⟨e, hex, ⟨d, hde, hfd⟩⟩
    exact ⟨d, hde.trans hex, hfd⟩

lemma isKappaCont_app_left (K : KappaCard.{u}) (x : K.Dom) : K.IsKappaCont (fun f => K.app f x) := by
  intro f b
  constructor
  · rintro ⟨e, hex, hfe⟩
    exact ⟨⟨{K.code (e, b)}, K.small_singleton _⟩, Set.singleton_subset_iff.mpr hfe,
      ⟨e, hex, Set.mem_singleton _⟩⟩
  · rintro ⟨d, hdf, ⟨e, hex, hde⟩⟩
    exact ⟨e, hex, hdf hde⟩

lemma isKappaCont_comp (K : KappaCard.{u}) {Φ Ψ : K.Dom → K.Dom}
    (hΦ : K.IsKappaCont Φ) (hΨ : K.IsKappaCont Ψ) : K.IsKappaCont (fun x => Φ (Ψ x)) := by
  intro x b
  constructor
  · intro hb
    obtain ⟨e, heΨ, hbe⟩ := (hΦ (Ψ x) b).mp hb
    have hwit : ∀ a : e.1, ∃ d : K.Small, d.1 ⊆ x ∧ a.1 ∈ Ψ d.1 :=
      fun a => (hΨ x a.1).mp (heΨ a.2)
    choose d hdsub hdmem using hwit
    let U : Set K.Base := ⋃ a : e.1, (d a).1
    have hU : #U < K.κ := K.small_iUnion e.2 (fun a => (d a).2)
    have hUx : U ⊆ x := Set.iUnion_subset (fun a => hdsub a)
    have heU : e.1 ⊆ Ψ U := by
      intro a ha
      exact hΨ.mono (Set.subset_iUnion (fun i : e.1 => (d i).1) ⟨a, ha⟩) (hdmem ⟨a, ha⟩)
    exact ⟨⟨U, hU⟩, hUx, hΦ.mono heU hbe⟩
  · rintro ⟨e, hex, hbe⟩
    exact hΦ.mono (hΨ.mono hex) hbe

lemma isKappaCont_union (K : KappaCard.{u}) {Φ Ψ : K.Dom → K.Dom}
    (hΦ : K.IsKappaCont Φ) (hΨ : K.IsKappaCont Ψ) : K.IsKappaCont (fun x => Φ x ∪ Ψ x) := by
  intro x b
  constructor
  · rintro (hb | hb)
    · obtain ⟨e, hex, hbe⟩ := (hΦ x b).mp hb
      exact ⟨e, hex, Or.inl hbe⟩
    · obtain ⟨e, hex, hbe⟩ := (hΨ x b).mp hb
      exact ⟨e, hex, Or.inr hbe⟩
  · rintro ⟨e, hex, hbe | hbe⟩
    · exact Or.inl (hΦ.mono hex hbe)
    · exact Or.inr (hΨ.mono hex hbe)

lemma isKappaCont_iUnion (K : KappaCard.{u}) {ι : Sort*} {Φ : ι → K.Dom → K.Dom}
    (hΦ : ∀ i, K.IsKappaCont (Φ i)) : K.IsKappaCont (fun x => ⋃ i, Φ i x) := by
  intro x b
  constructor
  · intro hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
    obtain ⟨e, hex, hbe⟩ := (hΦ i x b).mp hi
    exact ⟨e, hex, Set.mem_iUnion.mpr ⟨i, hbe⟩⟩
  · rintro ⟨e, hex, hbe⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hbe
    exact Set.mem_iUnion.mpr ⟨i, (hΦ i).mono hex hi⟩

lemma isKappaCont_app (K : KappaCard.{u}) {Φ Ψ : K.Dom → K.Dom}
    (hΦ : K.IsKappaCont Φ) (hΨ : K.IsKappaCont Ψ) : K.IsKappaCont (fun x => K.app (Φ x) (Ψ x)) := by
  intro x b
  constructor
  · rintro ⟨e, heΨ, hcode⟩
    obtain ⟨d1, hd1x, hd1mem⟩ := (hΦ x (K.code (e, b))).mp hcode
    have hwit : ∀ a : e.1, ∃ d : K.Small, d.1 ⊆ x ∧ a.1 ∈ Ψ d.1 :=
      fun a => (hΨ x a.1).mp (heΨ a.2)
    choose d2 hd2x hd2mem using hwit
    let U : Set K.Base := d1.1 ∪ ⋃ a : e.1, (d2 a).1
    have hU : #U < K.κ :=
      K.small_union d1.2 (K.small_iUnion e.2 (fun a => (d2 a).2))
    have hUx : U ⊆ x := Set.union_subset hd1x (Set.iUnion_subset hd2x)
    have hcodeU : K.code (e, b) ∈ Φ U := hΦ.mono Set.subset_union_left hd1mem
    have heU : e.1 ⊆ Ψ U := by
      intro a ha
      exact hΨ.mono
        ((Set.subset_iUnion (fun i : e.1 => (d2 i).1) ⟨a, ha⟩).trans Set.subset_union_right)
        (hd2mem ⟨a, ha⟩)
    exact ⟨⟨U, hU⟩, hUx, ⟨e, heU, hcodeU⟩⟩
  · rintro ⟨e, hex, hbe⟩
    exact K.app_mono (hΦ.mono hex) (hΨ.mono hex) hbe

lemma isKappaCont_lam (K : KappaCard.{u}) {F : K.Dom → K.Dom → K.Dom}
    (hF : ∀ y, K.IsKappaCont (fun x => F x y)) : K.IsKappaCont (fun x => K.lam (F x)) := by
  intro x g
  simpa [lam] using hF (K.code.symm g).1.1 x (K.code.symm g).2

/-! ### Standard SKJ combinators and Curry's `Y` -/

/-- Identity combinator `I = λ x. x`. -/
def combI (K : KappaCard.{u}) : K.Dom := K.lam id

/-- First-projection combinator `K = λ x y. x`. -/
def combK (K : KappaCard.{u}) : K.Dom := K.lam (fun x => K.lam (fun _ => x))

/-- Second-projection / false combinator `F = λ x y. y`. -/
def combF (K : KappaCard.{u}) : K.Dom := K.lam (fun _ => K.lam id)

/-- Join combinator `J = λ x y. x ∪ y`. -/
def combJ (K : KappaCard.{u}) : K.Dom := K.lam (fun x => K.lam (fun y => x ∪ y))

/-- Substitution combinator `S = λ x y z. (x z) (y z)`. -/
def combS (K : KappaCard.{u}) : K.Dom :=
  K.lam (fun x => K.lam (fun y => K.lam (fun z => K.app (K.app x z) (K.app y z))))

/-- Curry's fixed-point combinator `Y = λ f. (λ x. f (x x)) (λ x. f (x x))`. -/
def combY (K : KappaCard.{u}) : K.Dom :=
  K.lam (fun f =>
    let w := K.lam (fun x => K.app f (K.app x x))
    K.app w w)

theorem app_combI (K : KappaCard.{u}) (x : K.Dom) : K.app K.combI x = x :=
  K.app_lam K.isKappaCont_id x

theorem app_combK (K : KappaCard.{u}) (x y : K.Dom) : K.app (K.app K.combK x) y = x := by
  have h1 : K.app K.combK x = K.lam (fun _ => x) :=
    K.app_lam (K.isKappaCont_lam (fun _ => K.isKappaCont_id)) x
  rw [h1]
  exact K.app_lam (K.isKappaCont_const x) y

theorem app_combF (K : KappaCard.{u}) (x y : K.Dom) : K.app (K.app K.combF x) y = y := by
  have h1 : K.app K.combF x = K.lam id :=
    K.app_lam (K.isKappaCont_const (K.lam id)) x
  rw [h1]
  exact K.app_lam K.isKappaCont_id y

theorem app_combJ (K : KappaCard.{u}) (x y : K.Dom) : K.app (K.app K.combJ x) y = x ∪ y := by
  have h1 : K.app K.combJ x = K.lam (fun y => x ∪ y) :=
    K.app_lam (K.isKappaCont_lam (fun y => K.isKappaCont_union K.isKappaCont_id (K.isKappaCont_const y))) x
  rw [h1]
  exact K.app_lam (K.isKappaCont_union (K.isKappaCont_const x) K.isKappaCont_id) y

theorem app_combS (K : KappaCard.{u}) (x y z : K.Dom) :
    K.app (K.app (K.app K.combS x) y) z = K.app (K.app x z) (K.app y z) := by
  have h1 : K.app K.combS x = K.lam (fun y => K.lam (fun z => K.app (K.app x z) (K.app y z))) := by
    apply K.app_lam
    refine K.isKappaCont_lam (fun y => K.isKappaCont_lam (fun z => ?_))
    exact K.isKappaCont_app (K.isKappaCont_app_left z) (K.isKappaCont_const (K.app y z))
  have h2 : K.app (K.app K.combS x) y = K.lam (fun z => K.app (K.app x z) (K.app y z)) := by
    rw [h1]
    apply K.app_lam
    refine K.isKappaCont_lam (fun z => ?_)
    exact K.isKappaCont_app (K.isKappaCont_const (K.app x z)) (K.isKappaCont_app_left z)
  rw [h2]
  exact K.app_lam (K.isKappaCont_app (K.isKappaCont_app_right x) (K.isKappaCont_app_right y)) z

private lemma isKappaCont_W (K : KappaCard.{u}) :
    K.IsKappaCont (fun f => K.lam (fun x => K.app f (K.app x x))) :=
  K.isKappaCont_lam (fun x => K.isKappaCont_app_left (K.app x x))

private lemma isKappaCont_selfApp (K : KappaCard.{u}) (f : K.Dom) :
    K.IsKappaCont (fun x => K.app f (K.app x x)) :=
  K.isKappaCont_app (K.isKappaCont_const f)
    (K.isKappaCont_app K.isKappaCont_id K.isKappaCont_id)

theorem app_combY_unfold (K : KappaCard.{u}) (f : K.Dom) :
    let w := K.lam (fun x => K.app f (K.app x x))
    K.app K.combY f = K.app w w :=
  K.app_lam (K.isKappaCont_app K.isKappaCont_W K.isKappaCont_W) f

/-- `Y f` is a fixed point of `app f`. -/
theorem app_combY_fix (K : KappaCard.{u}) (f : K.Dom) :
    K.app f (K.app K.combY f) = K.app K.combY f := by
  let w := K.lam (fun x => K.app f (K.app x x))
  have hw : K.app K.combY f = K.app w w := K.app_combY_unfold f
  rw [hw]
  exact (K.app_lam (K.isKappaCont_selfApp f) w).symm

/-- `Y f` is contained in every pre-fixed point of `app f` (using `lt_code`). -/
theorem app_combY_le_of_prefix (K : KappaCard.{u}) (f p : K.Dom) (hp : K.app f p ⊆ p) :
    K.app K.combY f ⊆ p := by
  let w := K.lam (fun x => K.app f (K.app x x))
  have hmain : ∀ g : K.Base, g ∈ w → (K.code.symm g).1.1 ⊆ w → (K.code.symm g).2 ∈ p := by
    intro g
    induction g using WellFoundedLT.induction with
    | ind g ih =>
      intro hgw hsub
      rcases heq : K.code.symm g with ⟨e, b⟩
      have hg : g = K.code (e, b) := K.code.symm_apply_eq.mp heq
      rw [heq] at hsub
      have hb : b ∈ K.app f (K.app e.1 e.1) := by
        simpa [w, hg, K.mem_lam_code] using hgw
      have hee : K.app e.1 e.1 ⊆ p := by
        intro b' ⟨d, hde, hcode⟩
        have hlt : K.code (d, b') < g := by
          rw [hg]
          exact K.lt_code e b hcode
        have hmem := ih (K.code (d, b')) hlt (hsub hcode) (by
          simpa using hde.trans hsub)
        simpa using hmem
      exact hp (K.app_mono_right f hee hb)
  rw [K.app_combY_unfold f]
  intro b ⟨e, hew, hcode⟩
  have := hmain (K.code (e, b)) hcode (by simpa using hew)
  simpa using this

/-- Curry's `Y` computes the exact Knaster-Tarski least fixed point of `app f`. -/
theorem app_combY_eq_lfp (K : KappaCard.{u}) (f : K.Dom) :
    K.app K.combY f = OrderHom.lfp ⟨K.app f, K.app_mono_right f⟩ := by
  let F : K.Dom →o K.Dom := ⟨K.app f, K.app_mono_right f⟩
  apply le_antisymm
  · exact K.app_combY_le_of_prefix f (OrderHom.lfp F) (OrderHom.map_lfp F).le
  · exact OrderHom.lfp_le F (K.app_combY_fix f).le

theorem app_combY_combI (K : KappaCard.{u}) : K.app K.combY K.combI = ∅ := by
  apply Set.subset_empty_iff.mp
  exact K.app_combY_le_of_prefix K.combI ∅ (by simp [K.app_combI])

end KappaCard

end Hstar.KappaDomain

