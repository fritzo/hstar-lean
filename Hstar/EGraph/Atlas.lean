module

public import Hstar.Behavior
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Sound extensional E-graph atlases, CRDT merging, and hybrid amortization

Models a persistent extensional E-graph as a sound knowledge atlas over `Term`
modulo `H*` (`Observation.Behavior`):

1. **Horn and congruence closure (`Derives`):** Inductive closure of a set of
   certified order facts under reflexivity, transitivity, application
   monotonicity/congruence, `S`/`K` rules, and `J` join-semilattice laws, proved
   sound (`Derives.sound`), monotone (`Derives.mono`), and idempotent
   (`Derives.idemp`).
2. **Conflict-free CRDT join-semilattice (`Atlas`):** A sound atlas holds both
   certified positive order facts (`pos`) and negative separation facts (`neg`).
   Merging two worker atlases (`Atlas.merge`) is associative, commutative,
   idempotent, and automatically conflict-free (`Atlas.consistent`) even after
   full Horn/congruence closure. Folding distributed worker atlases
   (`Atlas.mergeList`) monotonically expands resolved queries and exhibits
   cross-worker deductive synergy (`Atlas.merge_synergy`).
3. **Amortized multi-query hybrid cost (`hybridRunCost_eq`,
   `hybrid_beats_online_iff`):** Formalizes a query stream served by
   `bulk atlas lookup + fallback prover on uncached classes + conflict-free
   merge`, proving the exact closed-form total cost
   `W_bulk + Q * c_hit + M * W_miss` where `M` is the number of distinct
   uncached classes encountered.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)

/-- Short alias for the concrete `H*` denotation of an SKJ term. -/
abbrev denoteTerm (t : Term) : Behavior := Algebra.denote t

/-- Inductive Horn, congruence, and SKJ closure of a set of certified order
facts `F ⊆ Term × Term`. -/
inductive Derives (F : Set (Term × Term)) : Term → Term → Prop where
  | base {u v : Term} : (u, v) ∈ F → Derives F u v
  | refl (u : Term) : Derives F u u
  | trans {u v w : Term} : Derives F u v → Derives F v w → Derives F u w
  | appMono {f₁ f₂ x₁ x₂ : Term} :
      Derives F f₁ f₂ → Derives F x₁ x₂ → Derives F (.app f₁ x₁) (.app f₂ x₂)
  | sLeft (f g x : Term) :
      Derives F (.app (.app (.app .s f) g) x) (.app (.app f x) (.app g x))
  | sRight (f g x : Term) :
      Derives F (.app (.app f x) (.app g x)) (.app (.app (.app .s f) g) x)
  | kLeft (x y : Term) : Derives F (.app (.app .k x) y) x
  | kRight (x y : Term) : Derives F x (.app (.app .k x) y)
  | joinLeft (x y : Term) : Derives F x (.app (.app .j x) y)
  | joinRight (x y : Term) : Derives F y (.app (.app .j x) y)
  | joinLub {x y z : Term} :
      Derives F x z → Derives F y z → Derives F (.app (.app .j x) y) z

/-- Derived extensional equality from `F`. -/
def DerivesEq (F : Set (Term × Term)) (u v : Term) : Prop :=
  Derives F u v ∧ Derives F v u

theorem DerivesEq.refl (F : Set (Term × Term)) (u : Term) : DerivesEq F u u :=
  ⟨.refl u, .refl u⟩

theorem DerivesEq.symm {F : Set (Term × Term)} {u v : Term} (h : DerivesEq F u v) :
    DerivesEq F v u := ⟨h.2, h.1⟩

theorem DerivesEq.trans {F : Set (Term × Term)} {u v w : Term}
    (h₁ : DerivesEq F u v) (h₂ : DerivesEq F v w) : DerivesEq F u w :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem DerivesEq.app {F : Set (Term × Term)} {f₁ f₂ x₁ x₂ : Term}
    (hf : DerivesEq F f₁ f₂) (hx : DerivesEq F x₁ x₂) :
    DerivesEq F (.app f₁ x₁) (.app f₂ x₂) :=
  ⟨.appMono hf.1 hx.1, .appMono hf.2 hx.2⟩

/-- Soundness of Horn/congruence closure in `H*`. -/
theorem Derives.sound {F : Set (Term × Term)}
    (hF : ∀ p ∈ F, denoteTerm p.1 ≤ denoteTerm p.2)
    {u v : Term} (h : Derives F u v) :
    denoteTerm u ≤ denoteTerm v := by
  induction h with
  | base hp => exact hF _ hp
  | refl _ => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | appMono _ _ ihf ihx => exact Behavior.app_mono ihf ihx
  | sLeft f g x =>
    exact (CombinatoryAlgebra.app_s (denoteTerm f) (denoteTerm g) (denoteTerm x)).le
  | sRight f g x =>
    exact (CombinatoryAlgebra.app_s (denoteTerm f) (denoteTerm g) (denoteTerm x)).symm.le
  | kLeft x y =>
    exact (CombinatoryAlgebra.app_k (denoteTerm x) (denoteTerm y)).le
  | kRight x y =>
    exact (CombinatoryAlgebra.app_k (denoteTerm x) (denoteTerm y)).symm.le
  | joinLeft x y => exact le_sup_left (a := denoteTerm x) (b := denoteTerm y)
  | joinRight x y => exact le_sup_right (a := denoteTerm x) (b := denoteTerm y)
  | joinLub _ _ ihx ihy => exact sup_le ihx ihy

theorem DerivesEq.sound {F : Set (Term × Term)}
    (hF : ∀ p ∈ F, denoteTerm p.1 ≤ denoteTerm p.2)
    {u v : Term} (h : DerivesEq F u v) :
    denoteTerm u = denoteTerm v :=
  le_antisymm (h.1.sound hF) (h.2.sound hF)

theorem Derives.mono {F G : Set (Term × Term)} (hFG : F ⊆ G)
    {u v : Term} (h : Derives F u v) : Derives G u v := by
  induction h with
  | base hp => exact .base (hFG hp)
  | refl u => exact .refl u
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | appMono _ _ ihf ihx => exact .appMono ihf ihx
  | sLeft f g x => exact .sLeft f g x
  | sRight f g x => exact .sRight f g x
  | kLeft x y => exact .kLeft x y
  | kRight x y => exact .kRight x y
  | joinLeft x y => exact .joinLeft x y
  | joinRight x y => exact .joinRight x y
  | joinLub _ _ ihx ihy => exact .joinLub ihx ihy

/-- `Derives` is idempotent (a true closure operator). -/
theorem Derives.idemp {F : Set (Term × Term)} {u v : Term}
    (h : Derives {p | Derives F p.1 p.2} u v) : Derives F u v := by
  induction h with
  | base hp => exact hp
  | refl u => exact .refl u
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | appMono _ _ ihf ihx => exact .appMono ihf ihx
  | sLeft f g x => exact .sLeft f g x
  | sRight f g x => exact .sRight f g x
  | kLeft x y => exact .kLeft x y
  | kRight x y => exact .kRight x y
  | joinLeft x y => exact .joinLeft x y
  | joinRight x y => exact .joinRight x y
  | joinLub _ _ ihx ihy => exact .joinLub ihx ihy

/-- In `H*`, `J` is not below `K`: applying both to `⊥` and `TOP` gives `TOP`
versus `⊥`. -/
theorem not_denoteTerm_j_le_k : ¬ denoteTerm .j ≤ denoteTerm .k := by
  intro hjk
  have h1 : Behavior.app (Behavior.app (denoteTerm .j) ⊥) Top.top ≤
      Behavior.app (Behavior.app (denoteTerm .k) ⊥) Top.top :=
    Behavior.app_mono (Behavior.app_mono hjk le_rfl) le_rfl
  have htop : (Top.top : Behavior) ≤ Behavior.app (Behavior.app (denoteTerm .j) ⊥) Top.top :=
    le_sup_right (a := (⊥ : Behavior)) (b := (Top.top : Behavior))
  have hk : Behavior.app (Behavior.app (denoteTerm .k) ⊥) Top.top = ⊥ :=
    CombinatoryAlgebra.app_k (⊥ : Behavior) (Top.top : Behavior)
  rw [hk] at h1
  exact Behavior.bot_ne_top (le_antisymm bot_le (htop.trans h1))

/-- **Soundness fragility of congruence/Horn amplification:** any fact set `F`
that derives the single false inequality `J ⊑ K` collapses the entire closure
`DerivesEq F` to the universal relation on `Term`. -/
theorem Derives.trivializes_of_j_le_k {F : Set (Term × Term)} (hjk : Derives F .j .k)
    (u v : Term) : DerivesEq F u v := by
  have hle : ∀ a b : Term, Derives F a b := fun a b =>
    (Derives.joinRight b a).trans
      ((Derives.appMono (Derives.appMono hjk (.refl b)) (.refl a)).trans (.kLeft b a))
  exact ⟨hle u v, hle v u⟩

/-- Importing the single false fact `(.j, .k)` collapses every pair of terms. -/
theorem Derives.false_j_le_k_trivializes (u v : Term) : DerivesEq {(.j, .k)} u v :=
  Derives.trivializes_of_j_le_k (.base (Set.mem_singleton (Term.j, Term.k))) u v

/-! ### Sound Extensional E-Graph Atlas (Monotone CRDT) -/

/-- A sound extensional E-graph atlas holding certified positive order facts
(`denoteTerm u ≤ denoteTerm v`) and negative separations
(`¬ denoteTerm u ≤ denoteTerm v`). -/
structure Atlas where
  pos : Set (Term × Term)
  neg : Set (Term × Term)
  pos_sound : ∀ p ∈ pos, denoteTerm p.1 ≤ denoteTerm p.2
  neg_sound : ∀ p ∈ neg, ¬ denoteTerm p.1 ≤ denoteTerm p.2

namespace Atlas

@[ext]
theorem ext {A B : Atlas} (hp : A.pos = B.pos) (hn : A.neg = B.neg) : A = B := by
  cases A; cases B; simp only [mk.injEq]; exact ⟨hp, hn⟩

/-- Empty sound atlas (still derives all base SKJ/join laws via `Derives`). -/
def empty : Atlas where
  pos := ∅
  neg := ∅
  pos_sound _ hp := hp.elim
  neg_sound _ hn := hn.elim

/-- Import a single externally certified inequality `u ⊑ v`. -/
def ofPos {u v : Term} (h : denoteTerm u ≤ denoteTerm v) : Atlas where
  pos := {(u, v)}
  neg := ∅
  pos_sound p hp := by rcases hp with rfl; exact h
  neg_sound _ hn := hn.elim

/-- Import a single externally certified equality `u = v` (e.g. from Lean). -/
def ofEq {u v : Term} (h : denoteTerm u = denoteTerm v) : Atlas where
  pos := {(u, v), (v, u)}
  neg := ∅
  pos_sound p hp := by
    rcases hp with rfl | rfl
    · exact h.le
    · exact h.symm.le
  neg_sound _ hn := hn.elim

/-- Import a single externally certified negative witness `u ⋢ v`. -/
def ofNeg {u v : Term} (h : ¬ denoteTerm u ≤ denoteTerm v) : Atlas where
  pos := ∅
  neg := {(u, v)}
  pos_sound _ hp := hp.elim
  neg_sound p hn := by rcases hn with rfl; exact h

/-- Conflict-free merge of two sound atlases. -/
def merge (A B : Atlas) : Atlas where
  pos := A.pos ∪ B.pos
  neg := A.neg ∪ B.neg
  pos_sound p hp := hp.elim (A.pos_sound p) (B.pos_sound p)
  neg_sound p hn := hn.elim (A.neg_sound p) (B.neg_sound p)

/-- Fold a list of distributed worker atlases into one sound atlas. -/
def mergeList : List Atlas → Atlas
  | [] => empty
  | A :: rest => A.merge (mergeList rest)

/-- Monotone CRDT laws: `merge` is associative, commutative, and idempotent. -/
theorem merge_assoc (A B C : Atlas) : (A.merge B).merge C = A.merge (B.merge C) := by
  ext <;> simp [merge, Set.union_assoc]

theorem merge_comm (A B : Atlas) : A.merge B = B.merge A := by
  ext <;> simp [merge, Set.union_comm]

theorem merge_idem (A : Atlas) : A.merge A = A := by
  ext <;> simp [merge]

theorem merge_empty_left (A : Atlas) : empty.merge A = A := by
  ext <;> simp [merge, empty]

theorem merge_empty_right (A : Atlas) : A.merge empty = A := by
  ext <;> simp [merge, empty]

/-- Positive deductive cone of an atlas under Horn/congruence closure. -/
def PosClosure (A : Atlas) : Set (Term × Term) :=
  {p | Derives A.pos p.1 p.2}

/-- Conflict-freedom: no sound atlas (including any merge of distributed
workers) can simultaneously derive `u ⊑ v` and record `u ⋢ v`. -/
theorem consistent (A : Atlas) : Disjoint A.PosClosure A.neg := by
  rw [Set.disjoint_left]
  intro p hpos hneg
  exact A.neg_sound p hneg (hpos.sound A.pos_sound)

/-- Queries resolved (either positively derived or negatively refuted) by `A`. -/
def Resolves (A : Atlas) : Set (Term × Term) :=
  A.PosClosure ∪ A.neg

theorem merge_resolves_left (A B : Atlas) : A.Resolves ⊆ (A.merge B).Resolves := by
  intro p hp
  rcases hp with hpos | hneg
  · exact Or.inl (Derives.mono Set.subset_union_left hpos)
  · exact Or.inr (Or.inl hneg)

theorem merge_resolves_right (A B : Atlas) : B.Resolves ⊆ (A.merge B).Resolves := by
  rw [merge_comm]
  exact merge_resolves_left B A

theorem mergeList_resolves_of_mem {ws : List Atlas} {A : Atlas} (hA : A ∈ ws) :
    A.Resolves ⊆ (mergeList ws).Resolves := by
  induction ws with
  | nil => cases hA
  | cons W rest ih =>
    simp only [List.mem_cons] at hA
    rcases hA with rfl | hrest
    · exact merge_resolves_left A (mergeList rest)
    · exact (ih hrest).trans (merge_resolves_right W (mergeList rest))

/-- Cross-worker deductive synergy: if worker `A` certifies `u ⊑ v` and worker
`B` certifies `v ⊑ w`, their conflict-free merge derives `u ⊑ w` (and every
congruence instance `f u ⊑ f w`). -/
theorem merge_synergy (A B : Atlas) {u v w : Term}
    (hA : Derives A.pos u v) (hB : Derives B.pos v w) :
    Derives (A.merge B).pos u w ∧
      ∀ f : Term, Derives (A.merge B).pos (.app f u) (.app f w) := by
  have huw : Derives (A.merge B).pos u w :=
    (Derives.mono Set.subset_union_left hA).trans (Derives.mono Set.subset_union_right hB)
  exact ⟨huw, fun f => .appMono (.refl f) huw⟩

end Atlas

/-! ### Amortized multi-query hybrid cost bound -/

section HybridAmortization

variable {Q C : Type*} [DecidableEq C]

/-- Exact total query cost of a hybrid atlas serving a stream `qs`:
each query pays lookup cost `c_hit`; if its equivalence/congruence class
`equiv q` is not yet in `cached`, the fallback prover pays `W_miss` once and
merges `equiv q` into `cached` for all future queries. -/
def hybridRunCost (equiv : Q → C) (cached : Finset C) (c_hit W_miss : ℝ) : List Q → ℝ
  | [] => 0
  | q :: qs =>
    if equiv q ∈ cached then
      c_hit + hybridRunCost equiv cached c_hit W_miss qs
    else
      c_hit + W_miss + hybridRunCost equiv (insert (equiv q) cached) c_hit W_miss qs

/-- **Exact closed-form hybrid query cost:** over any stream `qs`, total query
cost equals `qs.length * c_hit + M * W_miss`, where `M` is the number of
distinct uncached classes `((qs.map equiv).toFinset \ cached₀).card`. -/
theorem hybridRunCost_eq (equiv : Q → C) (cached₀ : Finset C) (c_hit W_miss : ℝ)
    (qs : List Q) :
    hybridRunCost equiv cached₀ c_hit W_miss qs =
      (qs.length : ℝ) * c_hit +
        (((qs.map equiv).toFinset \ cached₀).card : ℝ) * W_miss := by
  induction qs generalizing cached₀ with
  | nil => simp [hybridRunCost]
  | cons q qs ih =>
    simp only [hybridRunCost, List.length_cons, List.map_cons, List.toFinset_cons]
    by_cases hmem : equiv q ∈ cached₀
    · rw [ite_eq_left hmem, ih cached₀]
      have hsdiff : insert (equiv q) (qs.map equiv).toFinset \ cached₀ =
          (qs.map equiv).toFinset \ cached₀ := by
        ext c
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hc⟩
          · exact (hc hmem).elim
          · exact ⟨hq, hc⟩
        · rintro ⟨hq, hc⟩
          exact ⟨Or.inr hq, hc⟩
      rw [hsdiff]
      push_cast
      rw [add_mul, one_mul, ← add_assoc, add_comm c_hit]
    · rw [ite_eq_right hmem, ih (insert (equiv q) cached₀)]
      have hnotmem : equiv q ∉ (qs.map equiv).toFinset \ insert (equiv q) cached₀ := by
        simp
      have hsdiff : insert (equiv q) (qs.map equiv).toFinset \ cached₀ =
          insert (equiv q) ((qs.map equiv).toFinset \ insert (equiv q) cached₀) := by
        ext c
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hc : c = equiv q
        · subst hc; simp [hmem]
        · simp [hc]
      rw [hsdiff, Finset.card_insert_of_notMem hnotmem]
      push_cast
      rw [add_mul, one_mul, add_mul, one_mul]
      simp only [add_assoc, add_left_comm, add_comm]

/-- Exact characterization of when a hybrid atlas (bulk build cost `W_bulk` +
lookup + fallback on misses + merge) strictly beats pure online proving
(`qs.length * W_miss`): precisely when the cache/congruence hit savings
`(qs.length - M) * W_miss` exceed `W_bulk + qs.length * c_hit`. -/
theorem hybrid_beats_online_iff (equiv : Q → C) (cached₀ : Finset C)
    (W_bulk c_hit W_miss : ℝ) (qs : List Q) :
    W_bulk + hybridRunCost equiv cached₀ c_hit W_miss qs < (qs.length : ℝ) * W_miss ↔
      W_bulk + (qs.length : ℝ) * c_hit <
        ((qs.length : ℝ) - (((qs.map equiv).toFinset \ cached₀).card : ℝ)) * W_miss := by
  rw [hybridRunCost_eq, ← add_assoc, sub_mul, lt_sub_iff_add_lt]

/-- With fixed per-query costs, the larger build strictly pays off exactly
above the break-even query volume. Equality gives equal total costs. -/
theorem build_search_break_even_iff {B₁ B₂ S₁ S₂ : ℝ} (hS : S₂ < S₁) (n : ℕ) :
    B₂ + (n : ℝ) * S₂ < B₁ + (n : ℝ) * S₁ ↔
      (B₂ - B₁) / (S₁ - S₂) < (n : ℝ) := by
  rw [div_lt_iff₀ (sub_pos.mpr hS), mul_sub, sub_lt_sub_iff, add_comm ((n : ℝ) * S₁)]

/-- If both the build and each search cost at least as much, the larger
investment cannot strictly win at any query volume. -/
theorem build_search_le_of_cost_le {B₁ B₂ S₁ S₂ : ℝ}
    (hB : B₁ ≤ B₂) (hS : S₁ ≤ S₂) (n : ℕ) :
    B₁ + (n : ℝ) * S₁ ≤ B₂ + (n : ℝ) * S₂ :=
  add_le_add hB (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))

/-- For nested initial caches with a common fallback cost, the larger build
saves one fallback per distinct queried class in the added cache.
Lookup costs can differ. -/
theorem hybrid_upgrade_cost_sub (equiv : Q → C) {cached₁ cached₂ : Finset C}
    (hcache : cached₁ ⊆ cached₂) (B₁ B₂ c₁ c₂ W : ℝ) (qs : List Q) :
    B₂ + hybridRunCost equiv cached₂ c₂ W qs - (B₁ + hybridRunCost equiv cached₁ c₁ W qs) =
      B₂ - B₁ + (qs.length : ℝ) * (c₂ - c₁) -
        (((qs.map equiv).toFinset ∩ (cached₂ \ cached₁)).card : ℝ) * W := by
  let seen := (qs.map equiv).toFinset
  have hsub : seen \ cached₂ ⊆ seen \ cached₁ := by
    intro a ha
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨hm, fun h => hn (hcache h)⟩
  have hdiff : (seen \ cached₁) \ (seen \ cached₂) = seen ∩ (cached₂ \ cached₁) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    by_cases hs : a ∈ seen <;> by_cases hc : a ∈ cached₂ <;> simp [hs, hc, and_comm]
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdiff] at hcard
  have hcast : ((seen \ cached₁).card : ℝ) =
      ((seen ∩ (cached₂ \ cached₁)).card : ℝ) + ((seen \ cached₂).card : ℝ) := by
    exact_mod_cast hcard.symm
  simp only [hybridRunCost_eq, ← show seen = (qs.map equiv).toFinset from rfl, hcast, mul_sub, add_mul]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The upgraded cache wins exactly when saved fallback costs exceed its
incremental build and lookup costs. -/
theorem hybrid_upgrade_break_even_iff (equiv : Q → C) {cached₁ cached₂ : Finset C}
    (hcache : cached₁ ⊆ cached₂) (B₁ B₂ c₁ c₂ W : ℝ) (qs : List Q) :
    B₂ + hybridRunCost equiv cached₂ c₂ W qs < B₁ + hybridRunCost equiv cached₁ c₁ W qs ↔
      B₂ - B₁ + (qs.length : ℝ) * (c₂ - c₁) <
        (((qs.map equiv).toFinset ∩ (cached₂ \ cached₁)).card : ℝ) * W := by
  rw [← sub_neg, hybrid_upgrade_cost_sub equiv hcache, sub_neg]

/-- With equal lookup charges, a finite cache upgrade can save at most one
fallback per added class, even on an arbitrarily long stream. -/
theorem hybrid_upgrade_never_wins (equiv : Q → C) {cached₁ cached₂ : Finset C}
    (hcache : cached₁ ⊆ cached₂) {B₁ B₂ c W : ℝ} (hW : 0 ≤ W)
    (hB : ((cached₂ \ cached₁).card : ℝ) * W ≤ B₂ - B₁) (qs : List Q) :
    B₁ + hybridRunCost equiv cached₁ c W qs ≤ B₂ + hybridRunCost equiv cached₂ c W qs := by
  rw [← not_lt, hybrid_upgrade_break_even_iff equiv hcache, sub_self, mul_zero, add_zero]
  exact not_lt.mpr ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hW).trans hB)

/-- Distinct misses never exceed the total query count. -/
theorem uncached_card_le_length (equiv : Q → C) (cached₀ : Finset C) (qs : List Q) :
    ((qs.map equiv).toFinset \ cached₀).card ≤ qs.length := by
  calc
    ((qs.map equiv).toFinset \ cached₀).card ≤ (qs.map equiv).toFinset.card :=
      Finset.card_le_card Finset.sdiff_subset
    _ ≤ (qs.map equiv).length := List.toFinset_card_le _
    _ = qs.length := List.length_map _

end HybridAmortization

end Hstar.EGraph
