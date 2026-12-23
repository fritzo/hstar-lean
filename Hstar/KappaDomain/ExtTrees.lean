module

public import Hstar.KappaDomain.ExtScott
public import Hstar.KappaDomain.ExtTypes
import Hstar.KappaDomain.Trees

/-!
# Indexed well-founded trees of closed graphs

The index determines legal labels, each label determines the branch domain,
and each branch determines its target index. Only the label and the function
of children are stored. Ordinary W-types use a single index.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal

universe u

/-- Data for an indexed W-type with small separated branch domains. -/
structure SignatureE (K : KappaCard.{u}) (I : Type u) where
  label : I → Set K.ExtDomain
  branch : (i : I) → label i → Set K.ExtDomain
  next : (i : I) → (a : label i) → branch i a → I
  labels : ∀ i, K.IsKappaSepE (label i)
  branches : ∀ i a, K.IsKappaSepE (branch i a)
  arity : ∀ i a, #(branch i a) < K.κ

namespace SignatureE

variable {K : KappaCard.{u}} {I : Type u} (D : K.SignatureE I)

/-- Well-founded trees with the specified result and child indices. -/
inductive IW : I → Type u
  | node (i : I) (a : D.label i) (f : ∀ b : D.branch i a, IW (D.next i a b)) : IW i

/-- Extend the child function on the legal branches. -/
noncomputable def children {i : I} (a : D.label i) (f : D.branch i a → K.ExtDomain) : K.ExtDomain :=
  K.extFunE (D.branches i a) fun b => by
    classical
    exact if h : b ∈ D.branch i a then f ⟨b, h⟩ else ⊥

lemma app_children {i : I} (a : D.label i) (f : D.branch i a → K.ExtDomain) (b : D.branch i a) :
    K.appE (D.children a f) b = f b := by
  rw [children, K.appE_extFunE _ _ b.property]
  simp [b.property]

/-- The Scott representation of a node takes a single binary handler. -/
noncomputable def encode {i : I} : D.IW i → K.ExtDomain
  | .node _ a f => K.scottPairE a (D.children a fun b => encode (f b))

theorem app_node {i : I} (a : D.label i) (f : ∀ b, D.IW (D.next i a b)) (k : K.ExtDomain) :
    K.appE (D.encode (.node i a f)) k =
      K.appE (K.appE k a) (D.children a fun b => D.encode (f b)) := by
  rw [encode, K.appE_scottPair]

theorem app_child {i : I} (a : D.label i) (f : ∀ b, D.IW (D.next i a b))
    (b : D.branch i a) :
    K.appE (K.appE (D.encode (.node i a f)) K.combF_E) b = D.encode (f b) := by
  rw [D.app_node, K.appE_combF, D.app_children]

/-- Each tree can be identified within its fiber by fewer than κ observations. -/
theorem detect_tree {i : I} (t : D.IW i) :
    K.DetectE (D.encode t) (fun y => ∀ s : D.IW i, D.encode s = y → s = t) := by
  induction t with
  | node i a f ih =>
    have root := ((D.labels i).detect a.property).pull (K.contE_left K.combK_E)
      ((D.app_node a f _).trans (K.appE_combK _ _))
    have sub (b : D.branch i a) := (ih b).pull
      (K.contE_app (K.contE_left K.combF_E) (K.contE_const b))
      (D.app_child a f b)
    refine (root.and (detectE_all (D.arity i a) sub)).imp ?_
    rintro _ ⟨p, q⟩ ⟨_, c, g⟩ rfl
    rw [D.app_node, K.appE_combK] at p
    obtain rfl : c = a := Subtype.ext (p c.property)
    congr 1
    exact funext fun b => q b (g b) (D.app_child c g b).symm

theorem encode_injective (i : I) : Function.Injective (D.encode (i := i)) := by
  intro s t h
  obtain ⟨_, hw, hp⟩ := D.detect_tree t
  exact hp _ hw s (h.trans (K.toExt_val _).symm)

/-- The carrier at a fixed index. -/
def iwSetE (i : I) : Set K.ExtDomain := Set.range (D.encode (i := i))

theorem isKappaSepE_iwSetE (i : I) : K.IsKappaSepE (D.iwSetE i) := by
  apply sepE_of_detect
  rintro _ ⟨t, rfl⟩
  refine (D.detect_tree t).imp ?_
  rintro _ h ⟨s, rfl⟩
  rw [h s rfl]

/-- Realize any domain-valued elimination on one fiber. -/
noncomputable def elim {i : I} (g : D.IW i → K.ExtDomain) : K.ExtDomain :=
  K.extFunE (D.isKappaSepE_iwSetE i) fun x => by
    classical
    exact if h : x ∈ D.iwSetE i then g (Classical.choose h) else ⊥

theorem app_elim {i : I} (g : D.IW i → K.ExtDomain) (t : D.IW i) :
    K.appE (D.elim g) (D.encode t) = g t := by
  have h : D.encode t ∈ D.iwSetE i := ⟨t, rfl⟩
  rw [elim, K.appE_extFunE _ _ h, dite_eq_left h, D.encode_injective i (Classical.choose_spec h)]

/-- The polynomial operation on families of carriers. A node holds a label
and a restricted dependent function into the indicated child fibers. -/
def layer (X : I → Set K.ExtDomain) (i : I) : Set K.ExtDomain :=
  {z | ∃ (a : D.label i) (f : K.ExtDomain),
    (∀ b : D.branch i a, K.appE f b ∈ X (D.next i a b)) ∧
    z = K.scottPairE a (K.appE (K.restrictOpE (D.branches i a)) f)}

private lemma children_eq {i : I} (a : D.label i) (g : D.branch i a → K.ExtDomain)
    (f : K.ExtDomain) (h : ∀ b : D.branch i a, K.appE f b = g b) :
    D.children a g = K.appE (K.restrictOpE (D.branches i a)) f := by
  unfold children
  apply K.extFunE_eq_restrict
  intro x hx
  simp only [dite_eq_left hx, h ⟨x, hx⟩]

theorem iwSetE_unfold : D.layer D.iwSetE = D.iwSetE := by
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
    exact congrArg (K.scottPairE a.val) (D.children_eq a _ _ (D.app_children a _))

/-- Induction on encoded trees excludes larger fixed points containing cycles. -/
theorem iwSetE_least {X : I → Set K.ExtDomain} (h : D.layer X ≤ X) : D.iwSetE ≤ X := by
  rintro i _ ⟨t, rfl⟩
  induction t with
  | node j a f ih =>
    apply h j
    refine ⟨a, D.children a (fun b => D.encode (f b)), fun b => ?_, ?_⟩
    · rw [D.app_children]
      exact ih b
    · rw [encode]
      exact congrArg (K.scottPairE a.val) (D.children_eq a _ _ (D.app_children a _))

/-- Forgetting index constraints gives an upper bound by an ordinary W-type. -/
theorem card_iwSetE (hω : ℵ₀ < K.κ) (hi : #I < K.κ)
    (ha : ∀ i, #(D.label i) < K.κ) (i : I) : #(D.iwSetE i) < K.κ := by
  let B := fun p : Σ j, D.label j => ↥(D.branch p.1 p.2)
  let eval : WType B → K.ExtDomain := WType.elim K.ExtDomain fun p =>
    K.scottPairE p.1.2 (D.children p.1.2 p.2)
  have hs : D.iwSetE i ⊆ Set.range eval := by
    rintro _ ⟨t, rfl⟩
    induction t with
    | node j a f ih =>
      choose g hg using ih
      refine ⟨.mk ⟨j, a⟩ g, ?_⟩
      rw [encode, ← funext hg]
      rfl
  refine ((mk_le_mk_of_subset hs).trans mk_range_le).trans_lt
    (Signature.small_w hω ?_ fun p => D.arity p.1 p.2)
  rw [mk_sigma]
  exact sum_lt_of_isRegular K.isRegular hi ha

end SignatureE

/-- Ordinary W-types specialize the indexed construction to one index. -/
def wSignatureE (K : KappaCard.{u}) {A : Set K.ExtDomain} (ha : K.IsKappaSepE A)
    {B : A → Set K.ExtDomain} (hb : ∀ a, K.IsKappaSepE (B a)) (hc : ∀ a, #(B a) < K.κ) :
    K.SignatureE PUnit where
  label _ := A
  branch _ := B
  next _ _ _ := .unit
  labels _ := ha
  branches _ := hb
  arity _ := hc

variable {K : KappaCard.{u}} {A : Set K.ExtDomain} (ha : K.IsKappaSepE A)
    {B : A → Set K.ExtDomain} (hb : ∀ a, K.IsKappaSepE (B a)) (hc : ∀ a, #(B a) < K.κ)

/-- Ordinary well-founded trees with labels in A and branch sets B. -/
def wSetE : Set K.ExtDomain := (K.wSignatureE ha hb hc).iwSetE .unit

theorem isKappaSepE_wSetE : K.IsKappaSepE (wSetE ha hb hc) :=
  (K.wSignatureE ha hb hc).isKappaSepE_iwSetE _

theorem card_wSetE (hω : ℵ₀ < K.κ) (h : #A < K.κ) : #(wSetE ha hb hc) < K.κ :=
  (K.wSignatureE ha hb hc).card_iwSetE hω (by simpa using K.nat_lt 1) (fun _ => h) _

end Hstar.KappaDomain.KappaCard
