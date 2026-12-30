module

public import Mathlib.Order.BooleanAlgebra.Basic

/-! # Nine laws for monotone transformations of a Boolean algebra
-/

@[expose] public section
namespace Hstar.Observation.Completion.TableLaws
/-- Each law is a single universally quantified comparison or equation. -/
inductive Law
  | extensive
  | reductive
  | idem
  | joinCompatible
  | meetCompatible
  | preservesJoin
  | preservesMeet
  | strict
  | total
  deriving DecidableEq

open Law
variable {α : Type*} [BooleanAlgebra α]

def Holds (p : α → α) : Law → Prop
  | extensive => ∀ x, x ≤ p x
  | reductive => ∀ x, p x ≤ x
  | idem => ∀ x, p (p x) = p x
  | joinCompatible => ∀ x y, p (p x ⊔ y) = p (x ⊔ y)
  | meetCompatible => ∀ x y, p (p x ⊓ y) = p (x ⊓ y)
  | preservesJoin => ∀ x y, p (x ⊔ y) = p x ⊔ p y
  | preservesMeet => ∀ x y, p (x ⊓ y) = p x ⊓ p y
  | strict => p ⊥ = ⊥
  | total => p Top.top = Top.top

/-- A small positive theory closed under exchanging join and meet. -/
structure Closed (t : Law → Prop) : Prop where
  et : t extensive → t total
  dz : t reductive → t strict
  edi : t extensive → t reductive → t idem
  ui : t joinCompatible → t idem
  mi : t meetCompatible → t idem
  iju : t idem → t preservesJoin → t joinCompatible
  iam : t idem → t preservesMeet → t meetCompatible
  eiu : t extensive → t idem → t joinCompatible
  dim : t reductive → t idem → t meetCompatible
  duj : t reductive → t joinCompatible → t preservesJoin
  dua : t reductive → t joinCompatible → t preservesMeet
  dji : t reductive → t preservesJoin → t idem
  dute : t reductive → t joinCompatible → t total → t extensive
  ema : t extensive → t meetCompatible → t preservesMeet
  emj : t extensive → t meetCompatible → t preservesJoin
  eai : t extensive → t preservesMeet → t idem
  emzd : t extensive → t meetCompatible → t strict → t reductive

variable {p : α → α}

/-- Join compatibility can take the place of join preservation in this classification. -/
theorem intersection (h : Monotone p) (d : Holds p reductive)
    (u : Holds p joinCompatible ∨ Holds p preservesJoin) (x : α) :
    p x = p Top.top ⊓ x := by
  have e : p Top.top ≤ p x ⊔ xᶜ := by
    rw [← sup_compl_eq_top (x := x)]
    cases u with
    | inl u => rw [← u]; exact d _
    | inr u => rw [u]; exact sup_le_sup le_rfl (d _)
  refine le_antisymm (le_inf (h le_top) (d x)) ((inf_le_inf_right x e).trans ?_)
  rw [inf_sup_right,inf_eq_left.mpr (d _),compl_inf_eq_bot,sup_bot_eq]

theorem union (h : Monotone p) (e : Holds p extensive)
    (u : Holds p meetCompatible ∨ Holds p preservesMeet) (x : α) :
    p x = p ⊥ ⊔ x :=
  @intersection αᵒᵈ _ p h.dual e u x

private theorem upper (h : Monotone p) (e : Holds p extensive) (i : Holds p idem) :
    Holds p joinCompatible := by
  intro x y
  refine le_antisymm ?_ (h (sup_le_sup (e x) le_rfl))
  rw [← i (x ⊔ y)]
  exact h (sup_le (h le_sup_left) (le_sup_right.trans (e _)))

private theorem meet_of_inter (h : Monotone p) (d : Holds p reductive)
    (u : Holds p joinCompatible) : Holds p preservesMeet := by
  intro x y
  rw [intersection h d (.inl u),intersection h d (.inl u) x,intersection h d (.inl u) y]
  rw [inf_inf_distrib_left]

private theorem join_of_inter (h : Monotone p) (d : Holds p reductive)
    (u : Holds p joinCompatible) : Holds p preservesJoin := by
  intro x y
  rw [intersection h d (.inl u),inf_sup_left,← intersection h d (.inl u),
    ← intersection h d (.inl u)]

private theorem idem_of_inter (h : Monotone p) (d : Holds p reductive)
    (j : Holds p preservesJoin) : Holds p idem := by
  intro x
  rw [intersection h d (.inr j) (p x),inf_eq_right.mpr (h le_top)]

private theorem lower_of_inter (h : Monotone p) (d : Holds p reductive)
    (u : Holds p joinCompatible) (t : Holds p total) : Holds p extensive := by
  intro x
  rw [intersection h d (.inl u),t,top_inf_eq]

theorem sound (h : Monotone p) : Closed (Holds p) where
  et e := le_antisymm le_top (e _)
  dz d := le_antisymm (d _) bot_le
  edi e d x := le_antisymm (d _) (e _)
  ui u x := by simpa only [sup_bot_eq] using u x ⊥
  mi u x := by simpa only [inf_top_eq] using u x Top.top
  iju i j x y := by rw [j,j,i]
  iam i a x y := by rw [a,a,i]
  eiu := upper h
  dim := @upper αᵒᵈ _ p h.dual
  duj := join_of_inter h
  dua := meet_of_inter h
  dji := idem_of_inter h
  dute := lower_of_inter h
  ema := @join_of_inter αᵒᵈ _ p h.dual
  emj := @meet_of_inter αᵒᵈ _ p h.dual
  eai := @idem_of_inter αᵒᵈ _ p h.dual
  emzd := @lower_of_inter αᵒᵈ _ p h.dual

end Hstar.Observation.Completion.TableLaws
