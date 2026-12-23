module

public import Hstar.KappaDomain.ExtSeparated
public import Hstar.KappaDomain.Types

/-! # Closed Scott data -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

variable (K : KappaCard.{u})

def scottPairE (a b : K.ExtDomain) := K.toExt (K.scottPair a.val b.val)

theorem appE_scottPair (a b k : K.ExtDomain) :
    K.appE (K.scottPairE a b) k = K.appE (K.appE k a) b := by
  rw [scottPairE, K.appE_toExt, K.app_scottPair]
  exact K.toExt_val (K.appE (K.appE k a) b)

/-- Dependent pairs, with no type or field names in the representation. -/
def sigmaSetE (A : Set K.ExtDomain) (B : K.ExtDomain → Set K.ExtDomain) : Set K.ExtDomain :=
  {z | ∃ a ∈ A, ∃ b ∈ B a, K.scottPairE a b = z}

theorem isKappaSepE_sigmaSetE {A : Set K.ExtDomain} {B : K.ExtDomain → Set K.ExtDomain}
    (ha : K.IsKappaSepE A) (hb : ∀ a ∈ A, K.IsKappaSepE (B a)) :
    K.IsKappaSepE (K.sigmaSetE A B) := by
  apply sepE_of_detect
  rintro _ ⟨a, h, b, g, rfl⟩
  refine (((ha.detect h).pull (K.contE_left K.combK_E)
    ((K.appE_scottPair a b _).trans (K.appE_combK a b))).and
    (((hb a h).detect g).pull (K.contE_left K.combF_E)
    ((K.appE_scottPair a b _).trans (K.appE_combF a b)))).imp ?_
  rintro _ ⟨p, q⟩ ⟨c, hc, d, hd, rfl⟩
  simp only [K.appE_scottPair, K.appE_combK, K.appE_combF] at p q
  obtain rfl := p hc
  rw [q hd]

theorem card_sigmaSetE {A : Set K.ExtDomain} {B : K.ExtDomain → Set K.ExtDomain}
    (ha : #A < K.κ) (hb : ∀ a ∈ A, #(B a) < K.κ) : #(K.sigmaSetE A B) < K.κ := by
  let f : (Σ a : A, B a.val) → K.ExtDomain := fun p => K.scottPairE p.1 p.2
  have hs : K.sigmaSetE A B ⊆ Set.range f := by
    rintro _ ⟨a, h, b, g, rfl⟩
    exact ⟨⟨⟨a, h⟩, ⟨b, g⟩⟩, rfl⟩
  refine ((mk_le_mk_of_subset hs).trans mk_range_le).trans_lt ?_
  rw [mk_sigma]
  exact sum_lt_of_isRegular K.isRegular ha fun a => hb _ a.property

def scottInE (t a : K.ExtDomain) := K.toExt (K.scottIn t.val a.val)

theorem appE_scottIn (t a l r : K.ExtDomain) :
    K.appE (K.appE (K.scottInE t a) l) r = K.appE (K.appE (K.appE t l) r) a := by
  rw [scottInE, K.appE_toExt, K.appE_toExt, K.app_scottIn]
  exact K.toExt_val (K.appE (K.appE (K.appE t l) r) a)

/-- Binary coproduct, with left tag K and right tag F. -/
def sumSetE (A B : Set K.ExtDomain) : Set K.ExtDomain :=
  K.scottInE K.combK_E '' A ∪ K.scottInE K.combF_E '' B

theorem card_sumSetE {A B : Set K.ExtDomain} (ha : #A < K.κ) (hb : #B < K.κ) :
    #(K.sumSetE A B) < K.κ :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt K.aleph0_le
    (mk_image_le.trans_lt ha) (mk_image_le.trans_lt hb))

theorem isKappaSepE_sumSetE {A B : Set K.ExtDomain} (ha : K.IsKappaSepE A) (hb : K.IsKappaSepE B) :
    K.IsKappaSepE (K.sumSetE A B) := by
  let test := fun l r z => K.appE (K.appE z l) r
  have cont (l r) : K.IsKappaContE (test l r) :=
    K.contE_app (K.contE_left l) (K.contE_const r)
  have aux (t a : K.ExtDomain) (ht : t ∈ K.boolSetE) {C : Set K.ExtDomain}
      (hc : K.IsKappaSepE C) (h : a ∈ C) :
      K.DetectE (K.scottInE t a) (fun y =>
        (test (K.appE K.combK_E K.combK_E) (K.appE K.combK_E K.combF_E) y ∈ K.boolSetE →
          test (K.appE K.combK_E K.combK_E) (K.appE K.combK_E K.combF_E) y = t) ∧
        (test K.combI_E K.combI_E y ∈ C → test K.combI_E K.combI_E y = a)) := by
    refine ((K.isKappaSepE_boolSetE.detect ht).pull (cont _ _) ?_).and
      ((hc.detect h).pull (cont _ _) ?_)
    all_goals
      rcases ht with rfl | ht
      · simp [test, K.appE_scottIn, K.appE_combK, K.appE_combF, K.appE_combI]
      · obtain rfl := Set.mem_singleton_iff.mp ht
        simp [test, K.appE_scottIn, K.appE_combK, K.appE_combI]
  apply sepE_of_detect
  rintro _ (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
  case' inl => refine (aux _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ha h).imp ?_
  case' inr => refine (aux _ _ (Set.mem_insert _ _) hb h).imp ?_
  all_goals
    rintro _ ⟨p, q⟩ (⟨b, g, rfl⟩ | ⟨b, g, rfl⟩) <;>
      simp only [test, K.appE_scottIn, K.appE_combK, K.appE_combF, K.appE_combI] at p q
    all_goals first
      | rw [q g]
      | exact (K.combK_E_ne_combF_E (p (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).elim
      | exact (K.combK_E_ne_combF_E (p (Set.mem_insert _ _)).symm).elim

def pairOpE := K.toExt K.pairOp

theorem appE_pairOp (a b : K.ExtDomain) :
    K.appE (K.appE K.pairOpE a) b = K.scottPairE a b := by
  rw [pairOpE, K.appE_toExt, K.appE_toExt, K.app_pairOp, scottPairE]

def inOpE (t : K.ExtDomain) := K.toExt (K.inOp t.val)

theorem appE_inOp (t a : K.ExtDomain) :
    K.appE (K.inOpE t) a = K.scottInE t a := by
  rw [inOpE, K.appE_toExt, K.app_inOp, scottInE]

local notation "TOP" => Top.top

lemma detect_topE : K.DetectE TOP (fun x => K.baseZero ∈ x.val) := by
  refine ⟨⟨{K.baseZero}, K.small_singleton _⟩, ?_, fun y hy =>
    K.le_app_extRetract y (hy (Set.mem_singleton _))⟩
  rw [K.val_topE]
  exact Set.subset_univ _

def scottNatE : ℕ → K.ExtDomain
  | 0 => K.combK_E
  | n + 1 => K.scottInE K.combF_E (scottNatE n)

theorem appE_succ (n : ℕ) (a b : K.ExtDomain) :
    K.appE (K.appE (K.scottNatE (n + 1)) a) b = K.appE b (K.scottNatE n) := by
  rw [scottNatE, K.appE_scottIn, K.appE_combF]

theorem toExt_scottNat (n : ℕ) : K.toExt (K.scottNat n) = K.scottNatE n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply K.extE
    intro a
    apply K.extE
    intro b
    rw [K.appE_succ, ← ih, K.appE_closed, K.appE_toExt, K.appE_toExt, scottNat,
      K.app_lam (K.isKappaCont_const _), K.app_lam (K.isKappaCont_app_left _)]

theorem detect_natE (n : ℕ) :
    K.DetectE (K.scottNatE n) (fun y => ∀ m, K.scottNatE m = y → m = n) := by
  let test := fun a b y => K.appE (K.appE y a) b
  have cont (a b) : K.IsKappaContE (test a b) := K.contE_app (K.contE_left _) (K.contE_const _)
  induction n with
  | zero =>
    refine (K.detect_topE.pull (cont TOP ⊥) (K.appE_combK _ _)).imp ?_
    rintro _ h (_ | m) rfl
    · rfl
    · simp only [test, K.appE_succ, K.appE_bot, K.val_botE] at h
      exact h.elim
  | succ n ih =>
    have h1 : test ⊥ TOP (K.scottNatE (n + 1)) = TOP :=
      (K.appE_succ n _ _).trans (K.appE_top _)
    have h2 : test ⊥ K.combI_E (K.scottNatE (n + 1)) = K.scottNatE n :=
      (K.appE_succ n _ _).trans (K.appE_combI _)
    refine ((K.detect_topE.pull (cont _ _) h1).and (ih.pull (cont _ _) h2)).imp ?_
    rintro _ ⟨h, g⟩ (_ | m) rfl
    · simp only [test, scottNatE, K.appE_combK, K.val_botE] at h
      exact h.elim
    · exact congrArg Nat.succ (g m ((K.appE_succ m _ _).trans (K.appE_combI _)).symm)

theorem scottNatE_injective : Function.Injective K.scottNatE := by
  intro i j h
  obtain ⟨_, hw, hp⟩ := K.detect_natE j
  exact hp _ hw i (h.trans (K.toExt_val _).symm)

def natSetE := Set.range K.scottNatE

theorem isKappaSepE_natSetE : K.IsKappaSepE K.natSetE := by
  apply sepE_of_detect
  rintro _ ⟨n, rfl⟩
  refine (K.detect_natE n).imp ?_
  rintro _ h ⟨m, rfl⟩
  rw [h m rfl]

theorem card_natSetE (hω : ℵ₀ < K.κ) : #(K.natSetE) < K.κ := by
  have h : #(Set.range K.scottNatE) ≤ ℵ₀ := by
    simpa using Cardinal.mk_range_le_lift (f := K.scottNatE)
  exact h.trans_lt hω

end Hstar.KappaDomain.KappaCard
