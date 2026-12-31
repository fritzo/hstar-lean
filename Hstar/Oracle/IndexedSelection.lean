module

public import Hstar.Oracle.IndexedTheory
public import Hstar.Oracle.RowSelection

/-! # Eight requirements on a stock of relations

Only two closure conditions on smallness remain. We may select a
minimal output from each row and name the image of each set under the
result. We may also form all subsets of a union in one operation.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership Hstar.Membership.Classes Hstar.Membership.Relations
namespace Selection
variable {A : Type}

def mix : Rule 0 := .all (.ex (.all (.iff (.mem 0 1)
  (.all (.imp (.mem 0 1) (.ex (.meet (.mem 0 4) (.mem 1 0))))))))

def select : Rule 0 := .all (.ex (.meet
  (.all (.all (.meet
    (.imp (.entry 3 1 0) (.ex (.entry 3 2 0)))
    (.imp (.entry 2 1 0) (.meet (.entry 3 1 0)
      (.all (.meet (.imp (.entry 3 2 0) (.eq 1 0))
        (.imp (.entry 4 2 0) (.neg (.mem 0 1))))))))))
  (.all (.ex (.all (.iff (.mem 0 1) (.ex (.meet (.mem 0 3) (.entry 4 0 1)))))))))

def inductiveSet : Rule 0 :=
  .ex (.meet (.ex (.meet (.mem 0 1) (.all (.neg (.mem 0 1)))))
    (.all (.imp (.mem 0 1)
      (.ex (.meet (.mem 0 2) (.all (.iff (.mem 0 1) (.either (.mem 0 2) (.eq 0 2)))))))))

def stockLaws : List (Rule 0) :=
  [.ofFormula extensionality,rows,pointRows,norRows,crossRows,inductiveSet,mix,select]

variable (e : Rel A) (c : A → Rel A)

theorem select_iff : select.trueAt e c Fin.elim0 ↔ Selection e (Named c) := by
  simp only [select,Rule.true_ex,Rule.true_imp,Rule.true_iff,Rule.trueAt]
  constructor
  · rintro k _ ⟨x,rfl⟩
    obtain ⟨q,h,d⟩ := k x
    refine ⟨c q,⟨q,rfl⟩,⟨fun a b => (h a b).1,fun a b i => ((h a b).2 i).1,?_,?_⟩,d⟩
    · exact fun a b z i => (((h a b).2 i).2 z).1
    exact fun a b z i => (((h a b).2 i).2 z).2
  intro k x
  obtain ⟨_,⟨q,rfl⟩,s,j⟩ := k (p := c x) ⟨x,rfl⟩
  exact ⟨q,fun a b => ⟨s.hit a b,fun i => ⟨s.sub _ _ i,fun z =>
    ⟨s.single a b z i,s.minimal a b z i⟩⟩⟩,j⟩

theorem iff : Models e c stockLaws ↔ SelectionLaws e (Named c) := by
  have h (p : Rel A) : Named c p ↔ ∃ i, ∀ x y, c i x y ↔ p x y := by
    exact ⟨fun ⟨i,j⟩ => ⟨i,by rw [j]; exact fun _ _ => Iff.rfl⟩,
      fun ⟨i,j⟩ => ⟨i,same j⟩⟩
  simp only [stockLaws,Models,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,select_iff,Rule.ofFormula_iff,rows,pointRows,norRows,crossRows,rowOf,
    inductiveSet,mix,Rule.true_ex,Rule.true_imp,Rule.true_either,Rule.true_iff,Rule.trueAt]
  constructor
  · rintro ⟨a,i,j,k,l,r,m,t⟩
    refine ⟨⟨a,(h _).mpr i,fun x => (h _).mpr (j x),?_,?_⟩,r,m,t⟩
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact (h _).mpr (k x y)
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact (h _).mpr (l x y)
  intro u
  have d (x : A) : Named c (c x) := ⟨x,rfl⟩
  exact ⟨u.ext,(h _).mp u.rows,fun x => (h _).mp (u.point x),
    fun x y => (h _).mp (u.nor (d x) (d y)),fun x y => (h _).mp (u.cross (d x) (d y)),
    u.limit,u.mix,u.select⟩

end Selection
end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
