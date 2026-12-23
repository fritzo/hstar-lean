module

public import Hstar.KappaDomain.Separated

/-!
# Nameless Scott pairs and sums

A small positive observation of a value can enforce a property of every
value passing that observation. Projections transport these tests.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

variable {K : KappaCard.{u}}

/-- A small subset of `x` suffices to establish `P`. -/
def Detect (K : KappaCard.{u}) (x : K.Dom) (P : K.Dom → Prop) : Prop :=
  ∃ w : K.Small, w.val ⊆ x ∧ ∀ y, w.val ⊆ y → P y

variable {x : K.Dom} {P Q : K.Dom → Prop}

lemma Detect.imp (h : K.Detect x P) (f : ∀ y, P y → Q y) : K.Detect x Q := by
  obtain ⟨w, hw, hp⟩ := h
  exact ⟨w, hw, fun y hy => f y (hp y hy)⟩

lemma Detect.and (h : K.Detect x P) (g : K.Detect x Q) :
    K.Detect x (fun y => P y ∧ Q y) := by
  obtain ⟨w, hw, hp⟩ := h
  obtain ⟨v, hv, hq⟩ := g
  exact ⟨⟨_, K.small_union w.property v.property⟩, Set.union_subset hw hv,
    fun y hy => ⟨hp y (Set.subset_union_left.trans hy), hq y (Set.subset_union_right.trans hy)⟩⟩

lemma detect_all {ι : Type u} (hι : #ι < K.κ) {R : ι → K.Dom → Prop}
    (h : ∀ i, K.Detect x (R i)) : K.Detect x (fun y => ∀ i, R i y) := by
  choose w hw hp using h
  exact ⟨⟨_, K.small_iUnion hι (fun i => (w i).property)⟩, Set.iUnion_subset hw,
    fun y hy i => hp i y ((Set.subset_iUnion _ i).trans hy)⟩

lemma Detect.pull {f : K.Dom → K.Dom} {z : K.Dom} (h : K.Detect z P)
    (hf : K.IsKappaCont f) (he : f x = z) : K.Detect x (fun y => P (f y)) := by
  subst z
  obtain ⟨w, hw, hp⟩ := h
  have ht (b : w.val) : K.Detect x (fun y => b.val ∈ f y) := by
    obtain ⟨v, hv, hb⟩ := (hf x b.val).mp (hw b.property)
    exact ⟨v, hv, fun _ hy => hf.mono hy hb⟩
  exact (detect_all w.property ht).imp fun y hy => hp (f y) fun b hb => hy ⟨b, hb⟩

lemma IsKappaSep.detect {A : Set K.Dom} (h : K.IsKappaSep A) (hx : x ∈ A) :
    K.Detect x (fun y => y ∈ A → y = x) := by
  obtain ⟨w, hw, hp⟩ := h x hx
  exact ⟨w, hw, fun y hy ha => hp y ha hy⟩

lemma sep_of_detect {A : Set K.Dom}
    (h : ∀ a ∈ A, K.Detect a (fun y => y ∈ A → y = a)) : K.IsKappaSep A := by
  intro a ha
  obtain ⟨w, hw, hp⟩ := h a ha
  exact ⟨w, hw, fun y hy hs => hp y hs hy⟩

variable (K)

/-- One constructor with two fields. -/
def scottPair (a b : K.Dom) : K.Dom := K.lam fun k => K.app (K.app k a) b

theorem app_scottPair (a b k : K.Dom) :
    K.app (K.scottPair a b) k = K.app (K.app k a) b :=
  K.app_lam (K.isKappaCont_app (K.isKappaCont_app_left a) (K.isKappaCont_const b)) k

/-- Dependent pairs, with no type or field names in the representation. -/
def sigmaSet (A : Set K.Dom) (B : K.Dom → Set K.Dom) : Set K.Dom :=
  {z | ∃ a ∈ A, ∃ b ∈ B a, K.scottPair a b = z}

theorem isKappaSep_sigmaSet {A : Set K.Dom} {B : K.Dom → Set K.Dom}
    (ha : K.IsKappaSep A) (hb : ∀ a ∈ A, K.IsKappaSep (B a)) :
    K.IsKappaSep (K.sigmaSet A B) := by
  apply sep_of_detect
  rintro _ ⟨a, h, b, g, rfl⟩
  refine (((ha.detect h).pull (K.isKappaCont_app_left K.combK)
    ((K.app_scottPair a b _).trans (K.app_combK a b))).and
    (((hb a h).detect g).pull (K.isKappaCont_app_left K.combF)
    ((K.app_scottPair a b _).trans (K.app_combF a b)))).imp ?_
  rintro _ ⟨p, q⟩ ⟨c, hc, d, hd, rfl⟩
  simp only [K.app_scottPair, K.app_combK, K.app_combF] at p q
  obtain rfl := p hc
  rw [q hd]

theorem card_sigmaSet {A : Set K.Dom} {B : K.Dom → Set K.Dom}
    (ha : #A < K.κ) (hb : ∀ a ∈ A, #(B a) < K.κ) : #(K.sigmaSet A B) < K.κ := by
  let f : (Σ a : A, B a.val) → K.Dom := fun p => K.scottPair p.1 p.2
  have hs : K.sigmaSet A B ⊆ Set.range f := by
    rintro _ ⟨a, h, b, g, rfl⟩
    exact ⟨⟨⟨a, h⟩, ⟨b, g⟩⟩, rfl⟩
  refine ((mk_le_mk_of_subset hs).trans mk_range_le).trans_lt ?_
  rw [mk_sigma]
  exact sum_lt_of_isRegular K.isRegular ha fun a => hb _ a.property

/-- Two unary constructors. The Boolean tag selects a handler. -/
def scottIn (t a : K.Dom) : K.Dom :=
  K.lam fun l => K.lam fun r => K.app (K.app (K.app t l) r) a

theorem app_scottIn (t a l r : K.Dom) :
    K.app (K.app (K.scottIn t a) l) r = K.app (K.app (K.app t l) r) a := by
  unfold scottIn
  rw [K.app_lam (K.isKappaCont_lam fun y => K.isKappaCont_app
    (K.isKappaCont_app (K.isKappaCont_app_right t) (K.isKappaCont_const y))
    (K.isKappaCont_const a))]
  exact K.app_lam (K.isKappaCont_app (K.isKappaCont_app_right _) (K.isKappaCont_const a)) r

/-- Binary coproduct, with left tag K and right tag F. -/
def sumSet (A B : Set K.Dom) : Set K.Dom :=
  K.scottIn K.combK '' A ∪ K.scottIn K.combF '' B

theorem card_sumSet {A B : Set K.Dom} (ha : #A < K.κ) (hb : #B < K.κ) :
    #(K.sumSet A B) < K.κ :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt K.aleph0_le
    (mk_image_le.trans_lt ha) (mk_image_le.trans_lt hb))

theorem isKappaSep_sumSet {A B : Set K.Dom} (ha : K.IsKappaSep A) (hb : K.IsKappaSep B) :
    K.IsKappaSep (K.sumSet A B) := by
  let test := fun l r z => K.app (K.app z l) r
  have cont (l r) : K.IsKappaCont (test l r) :=
    K.isKappaCont_app (K.isKappaCont_app_left l) (K.isKappaCont_const r)
  have aux (t a : K.Dom) (ht : t ∈ K.boolSet) {C : Set K.Dom}
      (hc : K.IsKappaSep C) (h : a ∈ C) :
      K.Detect (K.scottIn t a) (fun y =>
        (test (K.app K.combK K.combK) (K.app K.combK K.combF) y ∈ K.boolSet →
          test (K.app K.combK K.combK) (K.app K.combK K.combF) y = t) ∧
        (test K.combI K.combI y ∈ C → test K.combI K.combI y = a)) := by
    refine ((K.isKappaSep_boolSet.detect ht).pull (cont _ _) ?_).and
      ((hc.detect h).pull (cont _ _) ?_)
    all_goals
      rcases ht with rfl | ht
      · simp [test, K.app_scottIn, K.app_combK, K.app_combF, K.app_combI]
      · obtain rfl := Set.mem_singleton_iff.mp ht
        simp [test, K.app_scottIn, K.app_combK, K.app_combI]
  apply sep_of_detect
  rintro _ (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
  case' inl => refine (aux _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ha h).imp ?_
  case' inr => refine (aux _ _ (Set.mem_insert _ _) hb h).imp ?_
  all_goals
    rintro _ ⟨p, q⟩ (⟨b, g, rfl⟩ | ⟨b, g, rfl⟩) <;>
      simp only [test, K.app_scottIn, K.app_combK, K.app_combF, K.app_combI] at p q
    all_goals first
      | rw [q g]
      | exact (K.combK_ne_combF (p (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).elim
      | exact (K.combK_ne_combF (p (Set.mem_insert _ _)).symm).elim

/-- Curried pair constructor. -/
def pairOp : K.Dom := K.lam fun a => K.lam (K.scottPair a)

theorem app_pairOp (a b : K.Dom) :
    K.app (K.app K.pairOp a) b = K.scottPair a b := by
  unfold pairOp scottPair
  rw [K.app_lam (K.isKappaCont_lam fun y => K.isKappaCont_lam fun k =>
    K.isKappaCont_app (K.isKappaCont_app_right k) (K.isKappaCont_const y))]
  exact K.app_lam (K.isKappaCont_lam fun k => K.isKappaCont_app_right (K.app k a)) b

/-- Curried injection with a fixed tag. -/
def inOp (t : K.Dom) : K.Dom := K.lam (K.scottIn t)

theorem app_inOp (t a : K.Dom) : K.app (K.inOp t) a = K.scottIn t a :=
  K.app_lam (K.isKappaCont_lam fun l => K.isKappaCont_lam fun r =>
    K.isKappaCont_app_right (K.app (K.app t l) r)) a

theorem app_inl (a l r : K.Dom) :
    K.app (K.app (K.app (K.inOp K.combK) a) l) r = K.app l a := by
  rw [K.app_inOp, K.app_scottIn, K.app_combK]

theorem app_inr (a l r : K.Dom) :
    K.app (K.app (K.app (K.inOp K.combF) a) l) r = K.app r a := by
  rw [K.app_inOp, K.app_scottIn, K.app_combF]

end Hstar.KappaDomain.KappaCard
