module

public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueFix

/-! # Finite programs recording all paths of a deterministic transition system -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest
open DataTerms (value)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "P" => embed (Algebra.denote Term.pair)

/-- Recursive step. The tail is indexed by arbitrary completed actions. -/
def node (d f : Completion) :=
  (S •ₐ (B •ₐ P •ₐ f)) ○ ((C •ₐ B •ₐ (C •ₐ d)) ○ B)

def record (d f : Completion) := Y •ₐ node d f

def test (d z : Completion) := C •ₐ (B •ₐ Y •ₐ
  ((C •ₐ B •ₐ ((C •ₐ B •ₐ (C •ₐ d)) ○ B)) ○ S ○ (B •ₐ P))) •ₐ z

theorem blue (f g x : Completion) : B •ₐ f •ₐ g •ₐ x = f •ₐ (g •ₐ x) := comp_apply ..

theorem pre (f g : Completion) : C •ₐ B •ₐ f •ₐ g = g ○ f := tran_apply ..

theorem test_at (d z f : Completion) : test d z •ₐ f = record d f •ₐ z := by
  rw [test,tran_apply]
  change ((Y ○ _) •ₐ f) •ₐ z = _
  rw [comp_apply,comp_apply,comp_apply,pre]
  rfl

theorem node_at (d f r z : Completion) :
    node d f •ₐ r •ₐ z = pair (f •ₐ z) (r ○ (C •ₐ d •ₐ z)) := by
  rw [node,comp_apply,comp_apply,pre,subs_apply,comp_apply,blue P f z]
  rfl

theorem unfold (d f z : Completion) :
    record d f •ₐ z = pair (f •ₐ z) (record d f ○ (C •ₐ d •ₐ z)) :=
  (congrArg (app · z) (UniqueFix.unfold _)).trans (node_at ..)

theorem next (d f z a : Completion) :
    (record d f ○ (C •ₐ d •ₐ z)) •ₐ a = record d f •ₐ (d •ₐ a •ₐ z) := by
  rw [comp_apply,tran_apply]

/-- Syntax for a specified transition and starting state. -/
def key (d z : Term) : Term :=
  let t := (Term.c ▹ Term.b ▹ (Term.c ▹ d)) ◆ Term.b
  let n := (Term.c ▹ Term.b ▹ t) ◆ Term.s ◆ (Term.b ▹ Term.pair)
  Term.c ▹ (Term.b ▹ Term.leastFixedPoint ▹ n) ▹ z

theorem value_key (u v : Term) : value (key u v) = test (value u) (value v) := by
  simp only [key,DataTerms.value_comp,DataTerms.value_app]
  rfl

end Hstar.Observation.Completion.TraceTest
