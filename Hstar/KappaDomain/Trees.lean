module

public import Hstar.KappaDomain.Scott
public import Hstar.KappaDomain.Types
public import Mathlib.Data.W.Basic
import Mathlib.Data.W.Cardinal

/-!
# Indexed well-founded trees

The index determines legal labels, each label determines the branch domain,
and each branch determines its target index. Only the label and the function
of children are stored. Ordinary W-types use a single index.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

/-- Data for an indexed W-type with small separated branch domains. -/
structure Signature (K : KappaCard.{u}) (I : Type u) where
  label : I → Set K.Dom
  branch : (i : I) → label i → Set K.Dom
  next : (i : I) → (a : label i) → branch i a → I
  labels : ∀ i, K.IsKappaSep (label i)
  branches : ∀ i a, K.IsKappaSep (branch i a)
  arity : ∀ i a, #(branch i a) < K.κ

namespace Signature

variable {K : KappaCard.{u}} {I : Type u} (D : K.Signature I)

/-- Well-founded trees with the specified result and child indices. -/
inductive IW : I → Type u
  | node (i : I) (a : D.label i) (f : ∀ b : D.branch i a, IW (D.next i a b)) : IW i

/-- Extend the child function on the legal branches. -/
noncomputable def children {i : I} (a : D.label i) (f : D.branch i a → K.Dom) : K.Dom :=
  K.extFun (D.branches i a) fun b => by
    classical
    exact if h : b ∈ D.branch i a then f ⟨b, h⟩ else ∅

lemma app_children {i : I} (a : D.label i) (f : D.branch i a → K.Dom) (b : D.branch i a) :
    K.app (D.children a f) b = f b := by
  rw [children, K.app_extFun _ _ b.property]
  simp [b.property]

/-- The Scott representation of a node takes a single binary handler. -/
noncomputable def encode {i : I} : D.IW i → K.Dom
  | .node _ a f => K.scottPair a (D.children a fun b => encode (f b))

theorem app_node {i : I} (a : D.label i) (f : ∀ b, D.IW (D.next i a b)) (k : K.Dom) :
    K.app (D.encode (.node i a f)) k =
      K.app (K.app k a) (D.children a fun b => D.encode (f b)) := by
  rw [encode, K.app_scottPair]

theorem app_child {i : I} (a : D.label i) (f : ∀ b, D.IW (D.next i a b))
    (b : D.branch i a) :
    K.app (K.app (D.encode (.node i a f)) K.combF) b = D.encode (f b) := by
  rw [D.app_node, K.app_combF, D.app_children]

/-- Each tree can be identified within its fiber by fewer than κ observations. -/
theorem detect_tree {i : I} (t : D.IW i) :
    K.Detect (D.encode t) (fun y => ∀ s : D.IW i, D.encode s = y → s = t) := by
  induction t with
  | node i a f ih =>
    have root := ((D.labels i).detect a.property).pull (K.isKappaCont_app_left K.combK)
      ((D.app_node a f _).trans (K.app_combK _ _))
    have sub (b : D.branch i a) := (ih b).pull
      (K.isKappaCont_app (K.isKappaCont_app_left K.combF) (K.isKappaCont_const b))
      (D.app_child a f b)
    refine (root.and (detect_all (D.arity i a) sub)).imp ?_
    rintro _ ⟨p, q⟩ ⟨_, c, g⟩ rfl
    rw [D.app_node, K.app_combK] at p
    obtain rfl : c = a := Subtype.ext (p c.property)
    congr 1
    exact funext fun b => q b (g b) (D.app_child c g b).symm

theorem encode_injective (i : I) : Function.Injective (D.encode (i := i)) := by
  intro s t h
  obtain ⟨_, hw, hp⟩ := D.detect_tree t
  exact hp _ hw s h

/-- The carrier at a fixed index. -/
def iwSet (i : I) : Set K.Dom := Set.range (D.encode (i := i))

theorem isKappaSep_iwSet (i : I) : K.IsKappaSep (D.iwSet i) := by
  apply sep_of_detect
  rintro _ ⟨t, rfl⟩
  refine (D.detect_tree t).imp ?_
  rintro _ h ⟨s, rfl⟩
  rw [h s rfl]

/-- Realize any domain-valued elimination on one fiber. -/
noncomputable def elim {i : I} (g : D.IW i → K.Dom) : K.Dom :=
  K.extFun (D.isKappaSep_iwSet i) fun x => by
    classical
    exact if h : x ∈ D.iwSet i then g (Classical.choose h) else ∅

theorem app_elim {i : I} (g : D.IW i → K.Dom) (t : D.IW i) :
    K.app (D.elim g) (D.encode t) = g t := by
  have h : D.encode t ∈ D.iwSet i := ⟨t, rfl⟩
  rw [elim, K.app_extFun _ _ h, dite_eq_left h, D.encode_injective i (Classical.choose_spec h)]

/-- The polynomial operation on families of carriers. A node holds a label
and a restricted dependent function into the indicated child fibers. -/
def layer (X : I → Set K.Dom) (i : I) : Set K.Dom :=
  {z | ∃ (a : D.label i) (f : K.Dom),
    (∀ b : D.branch i a, K.app f b ∈ X (D.next i a b)) ∧
    z = K.scottPair a (K.app (K.restrictOp (D.branches i a)) f)}

private lemma children_eq {i : I} (a : D.label i) (g : D.branch i a → K.Dom)
    (f : K.Dom) (h : ∀ b : D.branch i a, K.app f b = g b) :
    D.children a g = K.app (K.restrictOp (D.branches i a)) f := by
  rw [K.app_restrictOp, children]
  unfold extFun
  congr 1
  funext x
  congr 1
  funext b
  simp only [dite_eq_left b.property, h b]

theorem iwSet_unfold : D.layer D.iwSet = D.iwSet := by
  funext i
  apply Set.Subset.antisymm
  · rintro _ ⟨a, f, hf, rfl⟩
    choose g hg using hf
    refine ⟨.node i a g, ?_⟩
    rw [encode, D.children_eq a _ f (fun b => (hg b).symm)]
  · rintro _ ⟨⟨_, a, f⟩, rfl⟩
    refine ⟨a, D.children a (fun b => D.encode (f b)), fun b =>
      ⟨f b, (D.app_children a (fun x => D.encode (f x)) b).symm⟩, ?_⟩
    rw [encode]
    exact congrArg (K.scottPair a.val) (D.children_eq a _ _ (D.app_children a _))

/-- Induction on encoded trees excludes larger fixed points containing cycles. -/
theorem iwSet_least {X : I → Set K.Dom} (h : D.layer X ≤ X) : D.iwSet ≤ X := by
  rintro i _ ⟨t, rfl⟩
  induction t with
  | node j a f ih =>
    apply h j
    refine ⟨a, D.children a (fun b => D.encode (f b)), fun b => ?_, ?_⟩
    · rw [D.app_children]
      exact ih b
    · rw [encode]
      exact congrArg (K.scottPair a.val) (D.children_eq a _ _ (D.app_children a _))

theorem small_w {A : Type u} {B : A → Type u} (hω : ℵ₀ < K.κ)
    (ha : #A < K.κ) (hb : ∀ a, #(B a) < K.κ) : #(WType B) < K.κ := by
  let m := max (max ℵ₀ #A) (⨆ a, #(B a))
  have hm : m < K.κ := max_lt (max_lt hω ha)
    (iSup_lt_of_lt_cof_ord (by rwa [K.cof_ord]) hb)
  have hi : ℵ₀ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hp := (Cardinal.cantor m).le
  refine lt_of_le_of_lt (WType.cardinalMk_le_of_le ?_) (K.two_power_lt hm)
  calc
    _ ≤ sum (fun _ : A => 2 ^ m) := by
      apply sum_le_sum
      intro a
      calc
        _ ≤ (2 ^ m) ^ m := power_le_power_left (power_ne_zero _ two_ne_zero)
          ((le_ciSup Cardinal.bddAbove_of_small a).trans (le_max_right _ _))
        _ = 2 ^ m := by rw [← Cardinal.power_mul, mul_eq_self hi]
    _ = #A * 2 ^ m := by simp
    _ ≤ (2 ^ m) * (2 ^ m) := mul_le_mul_left
      (((le_max_right _ _).trans (le_max_left _ _)).trans hp) _
    _ = _ := mul_eq_self (hi.trans hp)

/-- Forgetting index constraints gives an upper bound by an ordinary W-type. -/
theorem card_iwSet (hω : ℵ₀ < K.κ) (hi : #I < K.κ)
    (ha : ∀ i, #(D.label i) < K.κ) (i : I) : #(D.iwSet i) < K.κ := by
  let B := fun p : Σ j, D.label j => ↥(D.branch p.1 p.2)
  let eval : WType B → K.Dom := WType.elim K.Dom fun p =>
    K.scottPair p.1.2 (D.children p.1.2 p.2)
  have hs : D.iwSet i ⊆ Set.range eval := by
    rintro _ ⟨t, rfl⟩
    induction t with
    | node j a f ih =>
      choose g hg using ih
      refine ⟨.mk ⟨j, a⟩ g, ?_⟩
      rw [encode, ← funext hg]
      rfl
  refine ((mk_le_mk_of_subset hs).trans mk_range_le).trans_lt
    (small_w hω ?_ fun p => D.arity p.1 p.2)
  rw [mk_sigma]
  exact sum_lt_of_isRegular K.isRegular hi ha

end Signature

/-- Ordinary W-types specialize the indexed construction to one index. -/
def wSignature (K : KappaCard.{u}) {A : Set K.Dom} (ha : K.IsKappaSep A)
    {B : A → Set K.Dom} (hb : ∀ a, K.IsKappaSep (B a)) (hc : ∀ a, #(B a) < K.κ) :
    K.Signature PUnit where
  label _ := A
  branch _ := B
  next _ _ _ := .unit
  labels _ := ha
  branches _ := hb
  arity _ := hc

variable {K : KappaCard.{u}} {A : Set K.Dom} (ha : K.IsKappaSep A)
    {B : A → Set K.Dom} (hb : ∀ a, K.IsKappaSep (B a)) (hc : ∀ a, #(B a) < K.κ)

/-- Ordinary well-founded trees with labels in A and branch sets B. -/
def wSet : Set K.Dom := (K.wSignature ha hb hc).iwSet .unit

theorem isKappaSep_wSet : K.IsKappaSep (wSet ha hb hc) :=
  (K.wSignature ha hb hc).isKappaSep_iwSet _

theorem card_wSet (hω : ℵ₀ < K.κ) (h : #A < K.κ) : #(wSet ha hb hc) < K.κ :=
  (K.wSignature ha hb hc).card_iwSet hω (by simpa using K.nat_lt 1) (fun _ => h) _

end Hstar.KappaDomain.KappaCard
