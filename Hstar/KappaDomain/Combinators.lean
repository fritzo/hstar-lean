module

public import Hstar.KappaDomain.Separated

/-!
# Composition, exchange and Boolean tests in the graph model

Application equations hold on the entire domain. Equality of functions
on arguments alone does not imply equality of arbitrary graphs.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable (K : KappaCard.{u})

/-- Composition, also the result of applying B twice. -/
def compose (f g : K.Dom) : K.Dom := K.lam fun x => K.app f (K.app g x)

theorem app_compose (f g x : K.Dom) :
    K.app (K.compose f g) x = K.app f (K.app g x) :=
  K.app_lam (K.isKappaCont_app (K.isKappaCont_const f) (K.isKappaCont_app_right g)) x

/-- B composes its first two arguments. -/
def combB : K.Dom := K.lam fun f => K.lam (K.compose f)

theorem app_combB (f g : K.Dom) : K.app (K.app K.combB f) g = K.compose f g := by
  unfold combB compose
  rw [K.app_lam (K.isKappaCont_lam fun y => K.isKappaCont_lam fun z =>
    K.isKappaCont_app_left (K.app y z))]
  exact K.app_lam (K.isKappaCont_lam fun z =>
    K.isKappaCont_app (K.isKappaCont_const f) (K.isKappaCont_app_left z)) g

/-- C exchanges the last two arguments. -/
def combC : K.Dom := K.lam fun f => K.lam fun y => K.lam fun x => K.app (K.app f x) y

theorem app_combC (f y x : K.Dom) :
    K.app (K.app (K.app K.combC f) y) x = K.app (K.app f x) y := by
  unfold combC
  rw [K.app_lam (K.isKappaCont_lam fun b => K.isKappaCont_lam fun a =>
    K.isKappaCont_app (K.isKappaCont_app_left a) (K.isKappaCont_const b))]
  rw [K.app_lam (K.isKappaCont_lam fun a => K.isKappaCont_app_right (K.app f a))]
  exact K.app_lam (K.isKappaCont_app (K.isKappaCont_app_right f) (K.isKappaCont_const y)) x

theorem combF_eq : K.combF = K.app K.combK K.combI :=
  (K.app_lam (K.isKappaCont_lam fun _ => K.isKappaCont_id) K.combI).symm

/-- The least base atom codes itself with empty input. -/
lemma exists_empty_loop : ∃ z, K.code (K.emptySmall, z) = z := by
  let h : (Set.univ : Set K.Base).Nonempty := ⟨K.baseZero, trivial⟩
  let z := wellFounded_lt.min _ h
  have hz (x : K.Base) : z ≤ x := not_lt.mp (wellFounded_lt.not_lt_min _ (Set.mem_univ x))
  obtain ⟨⟨e, b⟩, he⟩ := K.code.surjective z
  have hem : e = K.emptySmall := by
    apply Subtype.ext
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    exact (K.lt_code e b ha).not_ge (he.le.trans (hz a))
  subst e
  have hb := le_antisymm ((K.le_code_empty b).trans he.le) (hz b)
  subst b
  exact ⟨z, he⟩

lemma join_prefix {z : K.Base} (he : K.code (K.emptySmall, z) = z) :
    K.app K.combJ {x | x ≠ z} ⊆ {x | x ≠ z} := by
  let p : K.Dom := {x | x ≠ z}
  change K.app K.combJ p ⊆ p
  have hj : K.app K.combJ p = K.lam (fun y => p ∪ y) :=
    K.app_lam (K.isKappaCont_lam fun y =>
      K.isKappaCont_union K.isKappaCont_id (K.isKappaCont_const y)) p
  rw [hj]
  intro x hx heq
  subst x
  have hm := (K.mem_lam_code (fun y => p ∪ y) K.emptySmall z).mp (he.symm ▸ hx)
  exact hm.elim (fun hn => hn rfl) (fun hn => hn)

/-- Y J misses the least atom. The universal set must be interpreted separately. -/
theorem app_combY_combJ_ne_top : K.app K.combY K.combJ ≠ Set.univ := by
  obtain ⟨z, he⟩ := K.exists_empty_loop
  let p : K.Dom := {x | x ≠ z}
  have hp := K.join_prefix he
  intro ht
  exact K.app_combY_le_of_prefix K.combJ p hp (ht.symm ▸ Set.mem_univ z) rfl

/-- Map true to identity and false to the empty graph. -/
def toSemi : K.Dom := K.lam fun b => K.app (K.app b K.combI) ∅

theorem app_toSemi (b : K.Dom) : K.app K.toSemi b = K.app (K.app b K.combI) ∅ :=
  K.app_lam (K.isKappaCont_app (K.isKappaCont_app_left K.combI) (K.isKappaCont_const ∅)) b

/-- A total Boolean predicate on a carrier. -/
def TotalBool (A : Set K.Dom) (p : K.Dom) : Prop :=
  ∀ a ∈ A, K.app p a = K.combK ∨ K.app p a = K.combF

theorem semi_le_iff {b c : K.Dom} (hb : b = K.combK ∨ b = K.combF)
    (hc : c = K.combK ∨ c = K.combF) :
    K.app K.toSemi b ⊆ K.app K.toSemi c ↔ (b = K.combK → c = K.combK) := by
  have hn : ¬ K.combI ⊆ ∅ := by
    intro h
    have he := Set.subset_empty_iff.mp h
    have hm := K.app_combI K.combK
    rw [he, K.app_bot_left] at hm
    exact (show K.witKAtom ∈ (∅ : K.Dom) from hm.symm ▸ K.witKAtom_mem_combK)
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [K.app_toSemi, K.app_combK, K.app_combF, Ne.symm K.combK_ne_combF, hn]

/-- Boolean negation. -/
def boolNot : K.Dom := K.lam fun b => K.app (K.app b K.combF) K.combK

theorem app_boolNot (b : K.Dom) :
    K.app K.boolNot b = K.app (K.app b K.combF) K.combK :=
  K.app_lam (K.isKappaCont_app (K.isKappaCont_app_left _) (K.isKappaCont_const _)) b

/-- Conjunction. -/
def boolAnd : K.Dom := K.lam fun b => K.lam fun c => K.app (K.app b c) K.combF

theorem app_boolAnd (b c : K.Dom) :
    K.app (K.app K.boolAnd b) c = K.app (K.app b c) K.combF := by
  unfold boolAnd
  rw [K.app_lam (K.isKappaCont_lam fun x =>
    K.isKappaCont_app (K.isKappaCont_app_left x) (K.isKappaCont_const K.combF))]
  exact K.app_lam (K.isKappaCont_app (K.isKappaCont_app_right b) (K.isKappaCont_const _)) c

/-- Disjunction. -/
def boolOr : K.Dom := K.lam fun b => K.lam fun c => K.app (K.app b K.combK) c

theorem app_boolOr (b c : K.Dom) :
    K.app (K.app K.boolOr b) c = K.app (K.app b K.combK) c := by
  unfold boolOr
  rw [K.app_lam (K.isKappaCont_lam fun x =>
    K.isKappaCont_app (K.isKappaCont_app_left K.combK) (K.isKappaCont_const x))]
  exact K.app_lam (K.isKappaCont_app_right _) c

lemma app_iUnion {ι : Type u} (f : ι → K.Dom) (x : K.Dom) :
    K.app (⋃ i, f i) x = ⋃ i, K.app (f i) x := by
  ext b
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i, e, he, hi⟩
  · intro h
    obtain ⟨i, e, he, hi⟩ := Set.mem_iUnion.mp h
    exact ⟨e, he, Set.mem_iUnion.mpr ⟨i, hi⟩⟩

/-- Projected implication is exact as graph inclusion, even off the carrier. -/
theorem implication_iff {A : Set K.Dom} (ha : K.IsKappaSep A) {p q : K.Dom}
    (hp : K.TotalBool A p) (hq : K.TotalBool A q) :
    K.compose K.toSemi (K.extFun ha (K.app p)) ⊆
      K.compose K.toSemi (K.extFun ha (K.app q)) ↔
      ∀ a ∈ A, K.app p a = K.combK → K.app q a = K.combK := by
  constructor
  · intro h a hmem
    have he := K.app_mono_left a h
    simp only [K.app_compose, K.app_extFun ha _ hmem] at he
    exact (K.semi_le_iff (hp a hmem) (hq a hmem)).mp he
  · intro h
    apply K.lam_mono
    intro x
    rw [K.app_extFun_eq, K.app_extFun_eq, K.app_toSemi, K.app_toSemi,
      K.app_iUnion, K.app_iUnion, K.app_iUnion, K.app_iUnion]
    apply Set.iUnion_mono
    intro a
    split
    · have he := (K.semi_le_iff (hp _ a.property) (hq _ a.property)).mpr (h _ a.property)
      rwa [K.app_toSemi, K.app_toSemi] at he
    · exact Set.Subset.refl _

end Hstar.KappaDomain.KappaCard
