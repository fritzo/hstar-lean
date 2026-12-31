module

public import Hstar.Combinators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.ToAdditive
import Mathlib.Tactic.Bound.Init

/-! # Counting application subterms above a common library -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "C" => Term.c
local notation "B" => Term.b
variable {m n l : ℕ}

/-- The raw application subterms. The three leaves are free. -/
def parts : Term → Finset Term
  | .app f g => insert (.app f g) (parts f ∪ parts g)
  | _ => ∅

def overhead (lib : Finset Term) (t : Term) := (parts t \ lib).card

variable {lib : Finset Term} {f g t : Term}

theorem app_cost (lib : Finset Term) (f g : Term) :
    overhead lib (f ▹ g) ≤ overhead lib f + overhead lib g + 1 := by
  have sub : parts (f ▹ g) \ lib ⊆ insert (f ▹ g) ((parts f \ lib) ∪ (parts g \ lib)) := by
    intro t k
    simp only [parts,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_union] at k ⊢
    tauto
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))

def base := parts B ∪ parts C ∪ parts I

theorem free (h : parts t ⊆ lib) : overhead lib t = 0 := by
  rw [overhead,Finset.sdiff_eq_empty_iff_subset.mpr h]
  rfl

theorem comp_cost (a : base ⊆ lib) (f g : Term) :
    overhead lib (f ◆ g) ≤ overhead lib f + overhead lib g + 2 := by
  have b := free (t := B) (lib := lib)
    (fun _ i => a (Finset.mem_union_left _ (Finset.mem_union_left _ i)))
  have h := app_cost lib (B ▹ f) g
  have j := app_cost lib B f
  unfold Term.comp
  omega

theorem weaken {lib' : Finset Term} (j : lib ⊆ lib') (t : Term) : overhead lib' t ≤ overhead lib t :=
  Finset.card_le_card (fun _ p => Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp p).1,fun i => (Finset.mem_sdiff.mp p).2 (j i)⟩)

end Hstar.Observation.Completion.Reflection.Work.Action
