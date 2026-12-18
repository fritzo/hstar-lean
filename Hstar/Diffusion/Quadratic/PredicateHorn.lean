module

public import Hstar.Diffusion.Quadratic.HornCompiler

/-!
# Matching Horn clauses with multiple premises on each argument

The matcher uses a single event contained in every required event on
each side. Correlated tests on one input never become a product.

-/

@[expose] public section
namespace Hstar.Diffusion.Quadratic

variable {A B X E I : Type}

structure BinaryClause (I : Type) where
  left : List I
  right : List I
  result : I
  deriving DecidableEq, Repr

namespace BinaryClause

def Valid (P : I → Set X) (f : X → X → X) (c : BinaryClause I) : Prop :=
  ∀ x y, (∀ i ∈ c.left, x ∈ P i) → (∀ j ∈ c.right, y ∈ P j) → f x y ∈ P c.result

def Inclusions (P : I → Set X) (sub : I → I → Bool) : Prop :=
  ∀ i j, sub i j → P i ⊆ P j

/-- A wildcard may discharge only an empty conjunction. -/
def entails (sub : I → I → Bool) (a : Option I) (premises : List I) : Bool :=
  match a with
  | none => premises.isEmpty
  | some i => premises.all (sub i)

def matchesBody (sub : I → I → Bool) (i : I) (d : Rectangle I) (c : BinaryClause I) : Bool :=
  sub c.result i && entails sub d.left c.left && entails sub d.right c.right

/-- Supply only the bucket of clauses for the current operation. -/
def select (sub : I → I → Bool) (rules : List (BinaryClause I)) (i : I)
    (proposals : List (Rectangle I)) : List (Rectangle I) :=
  proposals.filter fun d => rules.any (matchesBody sub i d)

variable {P : I → Set X} {sub : I → I → Bool} {f : X → X → X}

theorem entails_sound (hs : Inclusions P sub) {a : Option I} {premises : List I}
    (h : entails sub a premises) {x : X} (hx : Rectangle.test P a x) :
    ∀ i ∈ premises, x ∈ P i := by
  cases a with
  | none =>
    cases premises with
    | nil => simp
    | cons => contradiction
  | some j => exact fun i hi => hs j i (List.all_eq_true.mp h i hi) hx

theorem select_sound (hs : Inclusions P sub) {rules : List (BinaryClause I)}
    (hr : ∀ c ∈ rules, Valid P f c) (i : I) (proposals : List (Rectangle I))
    (d : Rectangle I) (hd : d ∈ select sub rules i proposals)
    (x y : X) (hxy : d.holds P x y) : f x y ∈ P i := by
  obtain ⟨c, hc, hm⟩ := List.any_eq_true.mp (List.mem_filter.mp hd).2
  simp only [matchesBody, Bool.and_eq_true] at hm
  exact hs _ i hm.1.1 (hr c hc x y (entails_sound hs hm.1.2 hxy.1)
    (entails_sound hs hm.2 hxy.2))

variable {M : Algebra A B X} (T : PredicateTable M I)
  (sub sep : I → I → Bool) (hs : Inclusions T.event sub) (hd : Rectangle.Separates T.event sep)
  (rules : B → List (BinaryClause I))
  (hr : ∀ b, ∀ c ∈ rules b, Valid T.event (M.op b) c)
  (proposals : I → B → List (Rectangle I))

def augment (hs : Inclusions T.event sub) (hd : Rectangle.Separates T.event sep)
    (hr : ∀ b, ∀ c ∈ rules b, Valid T.event (M.op b) c)
    (proposals : I → B → List (Rectangle I)) : PredicateTable M I :=
  T.extend sep hd (fun i b => select sub (rules b) i (proposals i b))
    (fun i b => select_sound hs (hr b) i (proposals i b))

/-- Reuse the old gate when a different packing or an incomplete search
would give a weaker bound. -/
theorem augment_rate (G : Grammar A B) {v : I → ℝ} {N : ℕ} (h : T.Floors G N v)
    (k : ℕ) (l r : B → I) :
    PredicateTable.rate G l r ((augment T sub sep rules hs hd hr proposals).iter G v k) ≤
      PredicateTable.rate G l r (T.iter G v k) :=
  T.extend_rate sep hd _ _ G h k l r

end BinaryClause

end Hstar.Diffusion.Quadratic
