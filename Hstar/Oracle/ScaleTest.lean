module

public import Hstar.Oracle.LevelSelection
public import Hstar.Oracle.CoverTest

/-! # The two operations with additional preservation conditions -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Graded
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
variable {A : Type} (e : Rel A) (c : A → Rel A)

/-- A finite family is read by membership. A class is read by application. -/
def mark (d : Bool) {n : Nat} (x s : Fin n) : Rule n :=
  if d then .entry s x x else .mem x s

def marked (d : Bool) (s x : A) := if d then c s x x else e x s

theorem mark_iff (d : Bool) {n : Nat} (x s : Fin n) (v : Fin n → A) :
    (mark d x s).trueAt e c v ↔ marked e c d (v s) (v x) := by
  cases d <;> rfl

def trans (d : Bool) : Rule 1 := .all (.imp (mark d 0 1) Levels.trans)

def infinite (d : Bool) : Rule 1 :=
  .ex (.meet (.ofFormula inductiveAt) (.all (.imp (mark d 0 2) (.mem 1 0))))

def mix (d : Bool) : Rule 1 :=
  .all (.ex (.meet
    (.all (.iff (.mem 0 1) (.all (.imp (.mem 0 1) (.ex (.meet (.mem 0 4) (.mem 1 0)))))))
    (.all (.imp (mark d 0 3) (.imp (.mem 2 0) (.mem 1 0))))))

def bounded (d : Bool) : Rule 5 :=
  .all (.imp (mark d 0 5) (.imp (.mem 2 0) (.imp
    (.all (.imp (.mem 0 2) (.mem 0 1))) (.mem 1 0))))

def select (d : Bool) : Rule 1 := .all (.ex (.meet
  (.all (.all (.meet
    (.imp (.entry 3 1 0) (.ex (.entry 3 2 0)))
    (.imp (.entry 2 1 0) (.meet (.entry 3 1 0)
      (.all (.meet (.imp (.entry 3 2 0) (.eq 1 0))
        (.imp (.entry 4 2 0) (.neg (.mem 0 1))))))))))
  (.all (.ex (.meet
    (.all (.iff (.mem 0 1) (.ex (.meet (.mem 0 3) (.entry 4 0 1))))) (bounded d))))))

def test (d : Bool) := (trans d).meet ((infinite d).meet ((mix d).meet (select d)))

theorem test_iff (d : Bool) (v : Fin 1 → A) (h : Basis e (Named c)) :
    (test d).trueAt e c v ↔ Scales e (Named c) (marked e c d (v 0)) := by
  simp only [test,trans,Levels.trans,infinite,mix,select,bounded,mark_iff,Rule.ofFormula_iff,
    Rule.true_ex,Rule.true_imp,Rule.true_iff,Rule.trueAt]
  constructor
  · rintro ⟨a,i,m,k⟩
    refine ⟨h,a,i,m,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨q,f,d⟩ := k x
    refine ⟨c q,⟨q,rfl⟩,⟨fun u y => (f u y).1,fun u y j => ((f u y).2 j).1,?_,?_⟩,d⟩
    · exact fun u y z j => (((f u y).2 j).2 z).1
    exact fun u y z j => (((f u y).2 j).2 z).2
  intro k
  refine ⟨k.trans,k.infinite,k.mix,fun x => ?_⟩
  obtain ⟨_,⟨q,rfl⟩,s,j⟩ := k.select (p := c x) ⟨x,rfl⟩
  exact ⟨q,fun a b => ⟨s.hit a b,fun i => ⟨s.sub _ _ i,fun z =>
    ⟨s.single a b z i,s.minimal a b z i⟩⟩⟩,j⟩

def ask (n : Nat) : Rule 0 := .ex (.meet (test false) (.ex (.ofFormula (path n 0))))

theorem ask_iff (h : Basis e (Named c)) (n : Nat) :
    (ask n).trueAt e c Fin.elim0 ↔ SelectionLaws e (Named c) ∧ holds e (chain (n + 1)) := by
  rw [ask,Rule.true_ex,chain_iff]
  have k (s : A) := test_iff e c false (Fin.cases s Fin.elim0) h
  simp only [Rule.trueAt,k,marked,Bool.false_eq_true,ite_false,Rule.true_ex,Rule.ofFormula_iff,path_iff,scales_iff]
  exact ⟨fun ⟨s,⟨g,i⟩,t⟩ => ⟨g,s,i,t⟩,fun ⟨g,s,i,t⟩ => ⟨s,⟨g,i⟩,t⟩⟩

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Graded
