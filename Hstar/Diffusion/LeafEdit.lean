module

public import Hstar.Algebra

/-!
# Single-leaf edits between equivalence classes

A pair of selectors that differ by an allowed leaf edit gives a one-edit
bridge between any two represented classes. In the substitution, constant,
and join calculus the selectors can differ at an ordinary substitution or
constant leaf. Application to the two targets gives explicit representatives
and a size bound for a truncated syntax space.
-/

@[expose] public section

namespace Hstar

/-- The compatible closure of an allowed leaf replacement under binary
application. A derivation changes one occurrence, in either application field. -/
inductive LeafEdit {T : Type*} (apply : T → T → T) (replace : T → T → Prop) : T → T → Prop
  | leaf {s t : T} : replace s t → LeafEdit apply replace s t
  | left {s t : T} : LeafEdit apply replace s t → (u : T) →
      LeafEdit apply replace (apply s u) (apply t u)
  | right (u : T) {s t : T} : LeafEdit apply replace s t →
      LeafEdit apply replace (apply u s) (apply u t)

namespace LeafEdit

universe u v

variable {T : Type u} {D : Type v} {apply : T → T → T} {replace : T → T → Prop}

/-- An allowed leaf edit between a first and a second projection, tested
by applying to any two raw terms and comparing their classes. -/
def HasSelectorEdit (q : T → D) (apply : T → T → T) (replace : T → T → Prop) : Prop :=
  ∃ s t, LeafEdit apply replace s t ∧
    (∀ x y, q (apply (apply s x) y) = q x) ∧ (∀ x y, q (apply (apply t x) y) = q y)

theorem bridge {q : T → D} (h : HasSelectorEdit q apply replace) (x y : T) :
    ∃ s t, LeafEdit apply replace s t ∧ q s = q x ∧ q t = q y := by
  obtain ⟨s, t, edit, hs, ht⟩ := h
  exact ⟨apply (apply s x) y, apply (apply t x) y, (edit.left x).left y, hs x y, ht x y⟩

/-- In a quotient compatible with application in function position, when both
projections are representable, all pairs admit a bridge exactly when the
projections themselves admit one. -/
theorem hasSelectorEdit_iff {q : T → D}
    (congrApp : ∀ {s t}, q s = q t → ∀ x, q (apply s x) = q (apply t x))
    {first second : T} (hfirst : ∀ x y, q (apply (apply first x) y) = q x)
    (hsecond : ∀ x y, q (apply (apply second x) y) = q y) :
    HasSelectorEdit q apply replace ↔
      ∀ x y, ∃ s t, LeafEdit apply replace s t ∧ q s = q x ∧ q t = q y := by
  refine ⟨bridge, fun all => ?_⟩
  obtain ⟨s, t, edit, hs, ht⟩ := all first second
  exact ⟨s, t, edit, fun x y => (congrApp (congrApp hs x) y).trans (hfirst x y),
    fun x y => (congrApp (congrApp ht x) y).trans (hsecond x y)⟩

/-- With a single leaf symbol there is no replacement by a different symbol. -/
theorem not_of_empty_replacement {lhs rhs : T} (empty : ∀ x y, ¬ replace x y) :
    ¬ LeafEdit apply replace lhs rhs := by
  intro edit
  induction edit with
  | leaf h => exact empty _ _ h
  | left _ _ ih | right _ _ ih => exact ih

end LeafEdit

namespace Term

/-- A primitive symbol is a leaf of the raw application tree. -/
def IsLeaf : Term → Prop
  | .s | .k | .j => True
  | .app _ _ => False

/-- A change between distinct primitive symbols at one leaf. -/
abbrev SingleLeafEdit : Term → Term → Prop :=
  LeafEdit Term.app (fun lhs rhs => lhs.IsLeaf ∧ rhs.IsLeaf ∧ lhs ≠ rhs)

/-- Number of application nodes in a raw term. -/
def appCount : Term → Nat
  | .s | .k | .j => 0
  | .app f x => f.appCount + x.appCount + 1

theorem appCount_eq_of_singleLeafEdit {lhs rhs : Term} (h : SingleLeafEdit lhs rhs) :
    lhs.appCount = rhs.appCount := by
  induction h with
  | @leaf lhs rhs h =>
    cases lhs <;> cases rhs <;> simp_all [IsLeaf, appCount]
  | left _ _ ih | right _ _ ih => simp only [appCount, ih]

/-- First selector with a single editable leaf at its head. -/
def firstSelector : Term := .app (.app .s (.app .s .k)) .k

/-- Second selector with the same arguments and a different head leaf. -/
def secondSelector : Term := .app (.app .k (.app .s .k)) .k

theorem selector_leafEdit : SingleLeafEdit firstSelector secondSelector := by
  have changeHead : SingleLeafEdit .s .k := .leaf ⟨trivial, trivial, Term.noConfusion⟩
  exact (changeHead.left (.app .s .k)).left .k

private theorem sk_selects_second (x y : Term) : Reduces (.app (.app (.app .s .k) x) y) y :=
  .head (.s .k x y) (.single (.k y (.app x y)))

theorem firstSelector_apply (x y : Term) : Reduces (.app (.app firstSelector x) y) x :=
  .head (.app_left (.s (.app .s .k) .k x) y)
    (((sk_selects_second x (.app .k x)).app_left y).trans (.single (.k x y)))

theorem secondSelector_apply (x y : Term) : Reduces (.app (.app secondSelector x) y) y :=
  .head (.app_left (.app_left (.k (.app .s .k) .k) x) y) (sk_selects_second x y)

/-- In any quotient respecting substitution and constant reduction, every two
terms have representatives joined by one leaf change. The budget counts
applications and includes both terms and the common selector scaffold. -/
theorem bounded_leafEdit_bridge {D : Type*} (q : Term → D)
    (sound : ∀ {lhs rhs}, Step lhs rhs → q lhs = q rhs) (x y : Term) :
    ∃ lhs rhs, SingleLeafEdit lhs rhs ∧ q lhs = q x ∧ q rhs = q y ∧
      lhs.appCount = x.appCount + y.appCount + 5 ∧ rhs.appCount = x.appCount + y.appCount + 5 := by
  have reduce {lhs rhs : Term} (h : Reduces lhs rhs) : q lhs = q rhs := by
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (sound step)
  refine ⟨.app (.app firstSelector x) y, .app (.app secondSelector x) y,
    (selector_leafEdit.left x).left y, reduce (firstSelector_apply x y),
    reduce (secondSelector_apply x y), ?_, ?_⟩ <;>
    simp only [firstSelector, secondSelector, appCount] <;> omega

/-- The one-symbol combinator with `iota f = f S K`. -/
def iota : Term := .app (.app .c (.app (.app .c .identity) .s)) .k

end Term

namespace Algebra

open scoped Algebra

variable {D : Type*} [CombinatoryAlgebra D]

theorem iota_apply (f : D) : denote .iota ⬝ f = f ⬝ denote .s ⬝ denote .k := by
  change denote .c ⬝ (denote .c ⬝ denote .identity ⬝ denote .s) ⬝ denote .k ⬝ f = _
  rw [c_apply, c_apply, identity_apply]

/-- Substitution and constant combinators are generated by application from
one symbol. With a one-symbol alphabet, distinct-leaf replacement is empty. -/
theorem iota_generates_sk :
    let i : D := denote .iota
    let next : D → D := fun f => i ⬝ f
    next (next (next i)) = denote .k ∧ next (next (next (next i))) = denote .s := by
  have self (x : D) : denote .iota ⬝ denote .iota ⬝ x = x := by
    rw [iota_apply, iota_apply, s_apply, s_apply, k_apply]
  have second (x y : D) : denote .iota ⬝ (denote .iota ⬝ denote .iota) ⬝ x ⬝ y = y := by
    rw [iota_apply, self, s_apply, k_apply]
  have third : (denote .iota : D) ⬝ (denote .iota ⬝ (denote .iota ⬝ denote .iota)) = denote .k := by
    rw [iota_apply, second]
  exact ⟨third, by dsimp only; rw [third, iota_apply, k_apply]⟩

end Algebra
end Hstar
