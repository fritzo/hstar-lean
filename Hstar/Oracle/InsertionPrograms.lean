module

public import Hstar.Oracle.InsertionEquality
public import Hstar.Oracle.QuotientTerms

/-! # Hereditarily finite sets as a datatype of completed programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open DataPrograms DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def everyTerm := Term.leastFixedPoint ◆ (Term.b ▹ (DataTerms.dispatch ▹ (Term.k ▹ Term.identity))) ◆
    Term.c ◆ (Term.b ▹ Term.b)

def subsetTerm := Term.c ◆ (Term.b ▹ everyTerm) ◆ Term.c ◆ (Term.b ▹ scanTerm)

def equalTerm := Term.leastFixedPoint ▹ (compareTerm ▹ subsetTerm)

theorem value_every : value everyTerm = every := by
  simp only [everyTerm,value_comp,value_app]
  rfl

theorem value_subset : value subsetTerm = subset := by
  simp only [subsetTerm,value_comp,value_app,value_every,value_scan]
  rfl

theorem value_equal : value equalTerm = equal := by
  rw [equalTerm,value_app,value_app,value_subset]
  rfl

variable {α : Type} (A : DataPrograms α)

theorem onto : Function.Surjective (obj (A := A)) := by
  intro u
  induction u using Quotient.inductionOn with
  | _ x => exact ⟨x,rfl⟩

theorem identifies : A.trees.Identifies obj equal :=
  ⟨fun i j => (equal_signal i j).1,fun i j => (equal_signal i j).2⟩

def sets := (identifies A).quotient (onto A)

def present := A.trees.collapse equal

variable {A}

theorem present_at (x : A.Nodes) : app (present A) x.val = (sets A).point (obj x) :=
  (identifies A).collapse_at x

theorem present_eq (x y : A.Nodes) :
    app (present A) x.val = app (present A) y.val ↔ obj x = obj y :=
  (identifies A).equal (onto A) x y

theorem present_add (x y z : A.Nodes) :
    app (present A) (add x (add y z)).val = app (present A) (add y (add x z)).val :=
  (present_eq _ _).mpr (add_comm _ _ _)

theorem present_idem (x y : A.Nodes) :
    app (present A) (add x (add x y)).val = app (present A) (add x y).val :=
  (present_eq _ _).mpr (add_idem _ _)

theorem spells_sets {d : DataTerms} (h : d.Spells A) :
    (d.trees.quotient equalTerm).Spells (sets A) :=
  h.trees.quotient value_equal (identifies A) (onto A)

theorem value_present {d : DataTerms} (h : d.Spells A) :
    value (d.trees.collapse equalTerm) = present A := by
  rw [h.trees.collapse,value_equal]
  rfl

end Hstar.Observation.Completion.Insertion
