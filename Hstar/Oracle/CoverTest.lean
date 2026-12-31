module

public import Hstar.Oracle.IndexedTheory
public import Hstar.Oracle.RowSelection
public import Hstar.Oracle.UniverseChain
public import Hstar.Oracle.UniverseCover
import Hstar.Oracle.UniverseGraph

/-! # The ambient universe test without graph coding -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Levels
open Hstar.Membership Hstar.Membership.Hierarchy
open Hstar.Membership.Relations
open Classes (someIn every defines sub)
variable {A : Type} {e : Rel A} {c : A → Rel A} {n : Nat}

def trans : Rule (n + 1) := .all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2))))

def infinite : Rule (n + 1) := .ofFormula (someIn 0 (.and
  (someIn 0 (.all (.neg (.mem 0 1))))
  (every 0 (someIn 1 (defines 0 (.or (.mem 0 2) (.eq 0 2)))))))

def mixed : Rule (n + 1) :=
  .all (.imp (.mem 0 1) (.ex (.meet (.mem 0 2)
    (.all (.iff (.mem 0 1) (.all (.imp (.mem 0 1) (.ex (.meet (.mem 0 4) (.mem 1 0))))))))))

def hits : Rule (n + 1) := .all (.all (.imp (.mem 0 2) (.ex (.meet (.mem 0 3)
  (.all (.imp (.mem 0 2) (.all (.imp (.mem 0 5) (.imp (.entry 4 1 0)
    (.ex (.meet (.mem 0 3) (.entry 5 2 0))))))))))))

def test : Rule (n + 1) := trans.meet (infinite.meet (mixed.meet hits))

theorem test_iff (e : Rel A) (c : A → Rel A) (v : Fin (n + 1) → A) :
    test.trueAt e c v ↔ Cover e (Named c) (v 0) := by
  simp only [test,trans,infinite,mixed,hits,Rule.ofFormula_iff,Rule.true_imp,Rule.true_iff,
    Rule.true_ex,Rule.trueAt]
  constructor
  · rintro ⟨s,i,m,f⟩
    refine ⟨s,i,m,?_⟩
    rintro _ ⟨x,rfl⟩
    exact f x
  exact fun h => ⟨h.trans,h.infinite,h.mix,fun x => h.collect ⟨x,rfl⟩⟩

/-- One universe needs no set collecting the levels. -/
def request : Nat → Rule 0
  | 0 => .all (.eq 0 0)
  | 1 => .ex test
  | n + 2 => .ex (.meet (.all (.imp (.mem 0 1) test)) (.ex (.ofFormula (path (n+1) 0))))

theorem request_one (h : SelectionLaws e (Named c)) :
    (request 1).trueAt e c Fin.elim0 ↔ holds e one := by
  rw [request,Rule.true_ex]
  apply exists_congr
  intro u
  rw [test_iff,cover_iff h]
  exact (universe_iff e (Fin.cases u Fin.elim0)).symm

theorem request_many (h : SelectionLaws e (Named c)) (n : Nat) :
    (request (n + 2)).trueAt e c Fin.elim0 ↔ holds e (chain (n + 2)) := by
  rw [request,Rule.true_ex,chain_iff]
  apply exists_congr
  intro s
  rw [Rule.trueAt,Rule.trueAt,Rule.true_ex]
  refine and_congr (forall_congr' fun x => ?_) (exists_congr fun x => ?_)
  · rw [Rule.true_imp,test_iff,cover_iff h]
    rfl
  rw [Rule.ofFormula_iff,path_iff]
  rfl

def target : Nat → Sentence
  | 1 => one
  | n => chain n

theorem request_iff (h : SelectionLaws e (Named c)) (n : Nat) :
    (request n).trueAt e c Fin.elim0 ↔ holds e (target n) := by
  match n with
  | 0 => rfl
  | 1 => exact request_one h
  | n + 2 => exact request_many h n

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Levels
