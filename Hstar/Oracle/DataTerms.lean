module

public import Hstar.Oracle.SumPrograms
import Hstar.Oracle.CompletedOrder

/-! # Explicit finite syntax for data projections

Compositional translation from the syntax for the two input programs.
All equations hold in the completion, including on non-data inputs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation

structure DataTerms where
  enum : Term
  test : Term

namespace DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def value (t : Term) := embed (Algebra.denote t)

theorem value_app (t u : Term) : value (t ▹ u) = app (value t) (value u) :=
  (app_embed _ _).symm

theorem value_comp (t u : Term) : value (t ◆ u) = comp (value t) (value u) := by
  rw [Term.comp,value_app,value_app]
  rfl

theorem value_bot : value .bottom = embed (⊥ : Behavior) := by
  rw [value,Behavior.denote_bottom]

def shift (t : Term) := Term.c ▹ Term.b ▹ t

def project (a : DataTerms) := (shift a.test ◆ (selectorTerm ▹ a.enum)) ◆ (Term.b ▹ Term.div)

def one (x : Term) : DataTerms :=
  ⟨Term.c ▹ Term.identity ▹ x,Term.k ▹ (Term.k ▹ Term.identity)⟩

def curry := Term.c ▹ (Term.b ◆ Term.b) ▹ Term.pair

def testPair := Expr.closeFin DataPrograms.pairTestBody.bindFin.bindFin.bindFin.bindFin

def prod (a b : DataTerms) : DataTerms :=
  ⟨a.enum ◆ (Term.b ▹ b.enum) ◆ curry, testPair ▹ a.test ▹ b.test⟩

def dispatchBody : Expr (Fin 3) := .app (.app (.var 0) (.var 2)) (.var 1)
def dispatch := Expr.closeFin dispatchBody.bindFin.bindFin.bindFin

def onLeft := Term.c ▹ dispatch ▹ Term.bottom
def onRight := (dispatch ▹ Term.bottom) ◆ curry

def cases (p q : Term) := (Term.c ▹ Term.identity ▹ q) ◆ (Term.c ▹ Term.identity ▹ p)

def sum (a b : DataTerms) : DataTerms :=
  ⟨Term.j ▹ (a.enum ◆ shift .inl) ▹ (b.enum ◆ shift .inr),
    cases (onLeft ◆ a.test) ((dispatch ▹ Term.bottom) ◆ b.test)⟩

def treeStep (t : Term) :=
  (dispatch ▹ (onLeft ◆ t)) ◆ curry ◆ (Term.b ▹ onRight) ◆
    (Term.s ▹ testPair ▹ Term.identity)

def trees (a : DataTerms) : DataTerms :=
  ⟨Term.leastFixedPoint ▹ (binaryTerm ▹ (a.enum ◆ shift .inl) ▹
    ((Term.b ▹ Term.k) ◆ Term.pair)), Term.leastFixedPoint ▹ treeStep a.test⟩

structure Spells {α : Type} (t : DataTerms) (A : DataPrograms α) : Prop where
  enum : value t.enum = A.enum
  test : value t.test = A.test

variable {α β : Type} {a b : DataTerms} {A : DataPrograms α} {D : DataPrograms β}

theorem Spells.project (h : a.Spells A) : value a.project = A.project := by
  simp only [DataTerms.project,shift,value_comp,value_app,h.test,h.enum]
  rfl

theorem spells_one (x : Term) : (one x).Spells (DataPrograms.one (value x)) := by
  constructor <;> simp only [one,value_app] <;> rfl

theorem Spells.prod (h : a.Spells A) (g : b.Spells D) : (a.prod b).Spells (A.prod D) := by
  constructor
  · simp only [DataTerms.prod,value_comp,value_app,h.enum,g.enum]
    unfold curry
    rw [value_app,value_app,value_comp]
    rfl
  simp only [DataTerms.prod,value_app,h.test,g.test]
  rfl

theorem Spells.sum (h : a.Spells A) (g : b.Spells D) : (a.sum b).Spells (A.sum D) := by
  constructor
  · simp only [DataTerms.sum,shift,value_comp,value_app,h.enum,g.enum]
    change app (app (embed (Algebra.denote Term.j)) _) _ = _
    rw [j_apply]
    rfl
  simp only [DataTerms.sum,cases,onLeft,value_comp,value_app,value_bot,h.test,g.test]
  rfl

theorem Spells.trees (h : a.Spells A) : a.trees.Spells A.trees := by
  constructor
  · simp only [DataTerms.trees,shift,value_app,value_comp,h.enum]
    rfl
  simp only [DataTerms.trees,treeStep,onLeft,onRight,curry,value_app,value_comp,value_bot,h.test]
  rfl

end DataTerms
end Hstar.Observation.Completion
