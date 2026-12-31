module

public import Hstar.KernelQuote.Codec
public import Hstar.Oracle.SpineOrder

/-! # Separation by application and its consequences for equality -/

@[expose] public section
namespace Hstar.KernelQuote

local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "R" => (Term.k ▹ Term.identity)
local notation "Q" => Term.quoteTree

/-! ## An executable separating context for every pair of different quotes -/

open Development

/-- One list of arguments can force any requested pair of outputs. -/
def Apart (x y : Term) := ∀ a b : Term, ∃ p, Reduces (spine x p) a ∧ Reduces (spine y p) b

def body : Expr (Option (Option (Option (Option Empty)))) :=
  .app (.app (.var none) (.var (some (some (some none))))) (.var (some (some none)))

theorem node_step (x y z f : Term) :
    Reduces (Term.quotedNode ▹ x ▹ y ▹ z ▹ f) (f ▹ x ▹ y) :=
  ((Expr.abstract_apply_three body.abstract x y z).app_left f).trans
    (Expr.abstract_apply body (Expr.extend (Expr.extend (Expr.extend Empty.elim x) y) z) f)

theorem skip (x y b : Term) : Reduces (K ▹ (K ▹ b) ▹ x ▹ y) b :=
  .head (.app_left (.k _ _) _) (.single (.k _ _))

theorem left (x y : Term) : Reduces (Term.quotedNode ▹ x ▹ y ▹ K ▹ K) x :=
  (node_step ..).trans (.single (.k _ _))

theorem right (x y : Term) : Reduces (Term.quotedNode ▹ x ▹ y ▹ K ▹ R) y :=
  (node_step ..).trans (.head (.app_left (.k _ _) _) (identity_apply _))

/-- Supply the same arguments to both programs, stopping at the first different tag. -/
def route (a b : Term) : QuotedTree → QuotedTree → List Term
  | .leaf, _ => [a,K ▹ (K ▹ b)]
  | .node .., .leaf => [b,K ▹ (K ▹ a)]
  | .node x y, .node u v =>
    if x = u then K :: R :: route a b y v else K :: K :: route a b x u

theorem separate {t u : QuotedTree} (h : t ≠ u) (a b : Term) :
    Reduces (spine (Q t) (route a b t u)) a ∧ Reduces (spine (Q u) (route a b t u)) b := by
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => exact (h rfl).elim
    | node x y => exact ⟨.single (.k _ _),(node_step ..).trans (skip ..)⟩
  | node x y ih jh =>
    cases u with
    | leaf => exact ⟨(node_step ..).trans (skip ..),.single (.k _ _)⟩
    | node u v =>
      rw [route]
      split
      · next i =>
        have e := jh (show y ≠ v by rintro rfl; exact h (by rw [i]))
        exact ⟨(spine_le (right (Q x) (Q y)) _).trans e.1,
          (spine_le (right (Q u) (Q v)) _).trans e.2⟩
      next i =>
        have e := ih i
        exact ⟨(spine_le (left (Q x) (Q y)) _).trans e.1,
          (spine_le (left (Q u) (Q v)) _).trans e.2⟩

/-! ## Different kernel quotes force both negative comparisons in the Horn calculus -/

open Observation.Completion
open Reflection.Work
open Development
variable {α : Type} (c : Codec α) {x y : α} {s : Bundle}

theorem Apart.negative {a b : Term} (h : Apart a b) (i : Spine.rules ⊆ s) :
    Proves s (.nle a b) := by
  obtain ⟨p,j,k⟩ := h .top .bottom
  exact Spine.apart i p j k

theorem negative (i : Spine.rules ⊆ s) (h : x ≠ y) :
    Proves s (.nle (c.term x) (c.term y)) := by
  apply Apart.negative _ i
  exact fun a b => ⟨_,separate (show c.put x ≠ c.put y from fun e => h (c.injective e)) a b⟩

theorem order_iff (x y : α) :
    DataTerms.value (c.term x) ≤ DataTerms.value (c.term y) ↔ x = y := by
  constructor
  · intro h
    by_contra k
    exact (negative c (s := Spine.rules) (fun _ j => j) k).sound Spine.certified h
  rintro rfl
  exact le_rfl

theorem signed_iff (i : Spine.rules ⊆ s) (j : Certified s) (x y : α) :
    Proves s (.nle (c.term x) (c.term y)) ↔ x ≠ y := by
  exact ⟨fun h e => h.sound j ((order_iff c x y).mpr e), negative c i⟩

theorem congruent {a b : Term} (e : Proves s (.eq a b)) (p : List Term) :
    Proves s (.eq (spine a p) (spine b p)) := by
  induction p generalizing a b with
  | nil => exact e
  | cons _ _ ih => exact ih (.ap e (.refl _))

theorem Apart.collapse {x y : Term} (d : Apart x y) (i : Spine.rules ⊆ s)
    (e : Proves s (.eq x y)) (a b : Term) : Proves s (.eq a b) := by
  obtain ⟨r,p,q⟩ := d a b
  exact .trans (.symm (Spine.reduce i p)) (.trans (congruent e r) (Spine.reduce i q))

/-- This conclusion uses derivability alone, without a model assumption. -/
theorem collapse (i : Spine.rules ⊆ s) (h : x ≠ y) (e : Proves s (.eq (c.term x) (c.term y)))
    (a b : Term) : Proves s (.eq a b) := by
  apply Apart.collapse _ i e a b
  exact fun u v => ⟨_,separate (show c.put x ≠ c.put y from fun r => h (c.injective r)) u v⟩

def Nontrivial (s : Bundle) := ¬ ∀ a b, Proves s (.eq a b)

theorem equality_iff (i : Spine.rules ⊆ s) (j : Nontrivial s) (x y : α) :
    Proves s (.eq (c.term x) (c.term y)) ↔ x = y := by
  constructor
  · intro e
    by_contra h
    exact j (collapse c i h e)
  rintro rfl
  exact .refl _

end Hstar.KernelQuote
