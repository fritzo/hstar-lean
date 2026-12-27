module

public import Hstar.ForMathlib.Closure

/-!
# Computing rows of a local evolution by binary implications

A site first combines its left and central symbols, then combines this
intermediate value with the right symbol. No functionality is assumed
of a general implication relation. Functionality of the two local tables
suffices for exact readout on every row.
-/

@[expose] public section

namespace Hstar.LocalSaturation

open Closure

variable {X A B : Type}

/-- A system of implications with two positive premises. -/
def consequences {D : Type} (r : D → D → D → Prop) : Set D →o Set D where
  toFun s := {z | ∃ x ∈ s, ∃ y ∈ s, r x y z}
  monotone' := by
    rintro s t h z ⟨x, hx, y, hy, e⟩
    exact ⟨x, h hx, y, h hy, e⟩

/-- A row is indexed by sites X. The intermediate alphabet B may
for example consist of pairs of symbols of A. -/
structure Local (X A B : Type) where
  left : X → X
  right : X → X
  first : A → A → B
  second : B → A → A

namespace Local

variable (m : Local X A B) (initial : X → A)

/-- Ordinary synchronous evolution, independent of saturation. -/
def row : Nat → X → A
  | 0 => initial
  | n + 1 => fun i => m.second (m.first (row n (m.left i)) (row n i)) (row n (m.right i))

abbrev Fact (X A B : Type) := Nat × X × (A ⊕ B)

/-- Only rows through h are constructed. -/
inductive Rule (h : Nat) : Fact X A B → Fact X A B → Fact X A B → Prop
  | first {t : Nat} (ht : t < h) (i : X) (a b : A) :
      Rule h (t, m.left i, .inl a) (t, i, .inl b) (t, i, .inr (m.first a b))
  | second {t : Nat} (ht : t < h) (i : X) (b : B) (a : A) :
      Rule h (t, i, .inr b) (t, m.right i, .inl a) (t + 1, i, .inl (m.second b a))

def seeds (B : Type) : Set (Fact X A B) := {p | ∃ i, p = (0, i, .inl (initial i))}

private def model (h : Nat) : Set (Fact X A B) :=
  {p | match p with
    | (t, i, .inl a) => t ≤ h ∧ a = m.row initial t i
    | (t, i, .inr b) => t < h ∧ b = m.first (m.row initial t (m.left i)) (m.row initial t i)}

private theorem sound (h : Nat) :
    saturate (consequences (m.Rule h)) (seeds initial B) ≤ m.model initial h := by
  apply saturate_le
  · rintro _ ⟨i, rfl⟩
    exact ⟨Nat.zero_le _, rfl⟩
  · rintro _ ⟨_, hx, _, hy, rule⟩
    cases rule with
    | first ht i a b =>
      simp only [Set.mem_ofPred_eq, model] at hx hy
      exact ⟨ht, congrArg₂ m.first hx.2 hy.2⟩
    | second ht i b a =>
      simp only [Set.mem_ofPred_eq, model] at hx hy
      exact ⟨ht, congrArg₂ m.second hx.2 hy.2⟩

/-- Saturation computes exactly the requested finite portion of the evolution. -/
theorem mem_saturate_iff (h t : Nat) (i : X) (a : A) :
    (t, i, Sum.inl a) ∈ saturate (consequences (m.Rule h)) (seeds initial B) ↔
      t ≤ h ∧ a = m.row initial t i := by
  constructor
  · exact fun hp => m.sound initial h hp
  · rintro ⟨ht, rfl⟩
    induction t generalizing i with
    | zero => exact le_saturate (consequences (m.Rule h)) (seeds initial B) ⟨i, rfl⟩
    | succ t ih =>
      have prev (j : X) := ih j (Nat.le_of_succ_le ht)
      have step := map_saturate_le (consequences (m.Rule h)) (seeds initial B)
      have mid : (t, i, Sum.inr (m.first (m.row initial t (m.left i)) (m.row initial t i))) ∈
          saturate (consequences (m.Rule h)) (seeds initial B) :=
        step ⟨_, prev (m.left i), _, prev i, .first ht i _ _⟩
      exact step ⟨_, mid, _, prev (m.right i), .second ht i _ _⟩

end Local
end Hstar.LocalSaturation
