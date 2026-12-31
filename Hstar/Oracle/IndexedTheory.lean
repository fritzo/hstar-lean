module

public import Hstar.Oracle.IndexedLanguage
public import Hstar.Oracle.RowZFC

/-! # Six set laws and five laws about a stock of programs

The first-order meaning of the package is exactly closure of a stock
of binary relations with small images of partial functions.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership Hstar.Membership.Classes Hstar.Membership.Relations
variable {A : Type} {n : Nat}

def basic : List Sentence :=
  [extensionality,.all (.ex (Classes.union 0 1)),
   .all (.ex (defines 0 (sub 0 2))),
   .ex (.and (someIn 0 (.all (.neg (.mem 0 1))))
      (every 0 (someIn 1 (defines 0 (.or (.mem 0 2) (.eq 0 2)))))),
   foundation,.all (.imp (every 0 (inhabited 0)) (.imp (Classes.separate 0)
      (.ex (every 1 (singleHit 0 1)))))]

def rowOf (p : Rule (n + 3)) : Rule n := .ex (.all (.all (.iff (.entry 2 1 0) p)))
def rows : Rule 0 := rowOf (.mem 0 1)
def pointRows : Rule 0 := .all (rowOf (.eq 3 0))
def norRows : Rule 0 := .all (.all (rowOf (.neg (.either (.entry 4 1 0) (.entry 3 1 0)))))
def crossRows : Rule 0 :=
  .all (.all (rowOf (.ex (.meet (.entry 5 2 0) (.entry 4 1 0)))))
def images : Rule 0 :=
  .all (.imp (.all (.all (.all (.imp (.entry 3 2 1) (.imp (.entry 3 2 0) (.eq 1 0))))))
    (.all (.ex (.all (.iff (.mem 0 1) (.ex (.meet (.mem 0 3) (.entry 4 0 1))))))))

def laws : List (Rule 0) := basic.map Rule.ofFormula ++ [rows,pointRows,norRows,crossRows,images]

def Named (c : A → Rel A) (p : Rel A) := ∃ i, c i = p
def Models (e : Rel A) (c : A → Rel A) (t : List (Rule 0)) :=
  ∀ p ∈ t, p.trueAt e c Fin.elim0

variable (e : Rel A) (c : A → Rel A)


theorem stock_iff :
    Models e c [rows,pointRows,norRows,crossRows,images] ↔
      Named c (fun a x => e x a) ∧
      (∀ a, Named c (fun _ x => a = x)) ∧
      (∀ a b, Named c (fun x y => ¬ (c a x y ∨ c b x y))) ∧
      (∀ a b, Named c (fun x y => ∃ z, c a x z ∧ c b y z)) ∧
      ∀ i, Single (c i) → ∀ a, Small e (fun y => ∃ x, e x a ∧ c i x y) := by
  have h (p : Rel A) : Named c p ↔ ∃ i, ∀ x y, c i x y ↔ p x y := by
    exact ⟨fun ⟨i,j⟩ => ⟨i,by rw [j]; exact fun _ _ => Iff.rfl⟩,
      fun ⟨i,j⟩ => ⟨i,funext fun x => funext fun y => propext (j x y)⟩⟩
  simp only [Models,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    rows,pointRows,norRows,crossRows,images,rowOf,h,Rule.true_ex,Rule.true_imp,Rule.true_either,
    Rule.true_iff,Rule.trueAt]
  rfl

theorem laws_iff : Models e c laws ↔ Universe e (Named c) := by
  have k : Models e c laws ↔ models e basic ∧
      Models e c [rows,pointRows,norRows,crossRows,images] := by
    simp only [laws,Models,List.mem_append,List.mem_map,
      forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,or_imp,forall_and,Rule.ofFormula_iff]
    rfl
  rw [k,stock_iff]
  simp only [models,basic,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨⟨a,b,d,f,g,h⟩,i,j,k,l,m⟩
    refine ⟨⟨a,i,j,?_,?_⟩,?_,b,d,f,g,h⟩
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact k x y
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact l x y
    rintro _ ⟨x,rfl⟩
    exact m x
  intro u
  have d (x : A) : Named c (c x) := ⟨x,rfl⟩
  exact ⟨⟨u.ext,u.union,u.power,u.limit,u.foundation,u.choice⟩,u.rows,u.point,
    fun x y => u.nor (d x) (d y),fun x y => u.cross (d x) (d y),fun x => u.maps (d x)⟩

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
