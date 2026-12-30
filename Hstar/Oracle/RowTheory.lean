module

public import Hstar.Oracle.ClassSchemas
public import Hstar.Oracle.SmallImages

/-! # A finite presentation by rows

The first six sentences describe sets. Four close a stock of binary
tables. The last says that partial functions in this stock map small
collections to small collections.
-/

@[expose] public section
namespace Hstar.Membership.Rows
open Classes
variable {n : Nat}

/-- On the canonical code {x,{x,y}}, test for x and inspect the other
element. No assumption on the behavior of malformed codes is needed. -/
def cell (c x y : Fin n) :=
  someIn c (.and (.mem x.succ 0)
    (every 0 (.or (.eq 0 x.succ.succ) (pair 0 x.succ.succ y.succ.succ))))

def row (p : Formula (n + 3)) : Formula n :=
  .ex (allSets (allSets (.iff (cell 2 1 0) p)))

def singletonRows := allSets (row (.eq 3 0)) (n := 0)
def nor : Sentence := .all (.all (row (.neg (.or (cell 4 1 0) (cell 3 1 0)))))
def cross : Sentence :=
  .all (.all (row (someSet (.and (cell 5 2 0) (cell 4 1 0)))))
def maps : Sentence :=
  .all (.imp
    (allSets (allSets (allSets (.imp (.and (cell 3 2 1) (cell 3 2 0)) (.eq 1 0)))))
    (allSets (someSet (allSets (.iff (.mem 0 1) (someIn 2 (cell 4 0 1)))))))

def theory : List Sentence :=
  [extensionality,setUnion,powerset,limit,foundation,choice,
   row (.mem 0 1),singletonRows,nor,cross,maps]

universe u
variable {α : Type u} (r : α → α → Prop)

def Cell (c x y : α) := ∃ z, r z c ∧ r x z ∧ ∀ w, r w z → w = x ∨ Pair r w x y
def Row (p : α → α → Prop) :=
  ∃ c, ∀ x, IsSet r x → ∀ y, IsSet r y → (Cell r c x y ↔ p x y)
def Maps :=
  ∀ c, (∀ x, IsSet r x → ∀ y, IsSet r y → ∀ z, IsSet r z →
    Cell r c x y ∧ Cell r c x z → y = z) →
    ∀ a, IsSet r a → ∃ b, IsSet r b ∧ ∀ y, IsSet r y → (r y b ↔ ∃ x, r x a ∧ Cell r c x y)

structure Laws : Prop where
  ext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  union : ∀ a, IsSet r a → SetOf r (UnionMem r a)
  power : ∀ a, IsSet r a → SetOf r (fun x => Sub r x a)
  limit : Limit r
  foundation : ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y a → ¬r y x
  choice : Choice r
  rows : Row r (fun a x => r x a)
  point : ∀ a, IsSet r a → Row r (fun _ x => a = x)
  nor : ∀ a b, Row r (fun x y => ¬(Cell r a x y ∨ Cell r b x y))
  cross : ∀ a b, Row r (fun x y => ∃ z, IsSet r z ∧ Cell r a x z ∧ Cell r b y z)
  maps : Maps r

theorem theory_iff : models r theory ↔ Laws r := by
  simp only [models,theory,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨a,b,c,d,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,f,g,h,i,j,k,l⟩
  intro t
  exact ⟨t.ext,t.union,t.power,t.limit,t.foundation,t.choice,t.rows,t.point,t.nor,t.cross,t.maps⟩

def Named (p : Relations.Rel (Sets r)) := ∃ c, ∀ x y : Sets r, Cell r c x.1 y.1 ↔ p x y

namespace Laws
variable {r} (h : Laws r)
include h

theorem basis : Relations.Basis (belongs r) (Named r) where
  ext a b i := by
    refine Subtype.ext (h.ext _ _ (fun x => ⟨?_,?_⟩))
    · intro k
      exact (i ⟨x,a.1,k⟩).mp k
    · intro k
      exact (i ⟨x,b.1,k⟩).mpr k
  rows := by
    obtain ⟨c,i⟩ := h.rows
    exact ⟨c,fun x y => i _ x.2 _ y.2⟩
  point a := by
    obtain ⟨c,i⟩ := h.point _ a.2
    exact ⟨c,fun x y => (i _ x.2 _ y.2).trans ⟨Subtype.ext,congrArg Subtype.val⟩⟩
  nor := by
    rintro _ _ ⟨a,i⟩ ⟨b,j⟩
    obtain ⟨c,k⟩ := h.nor a b
    exact ⟨c,fun x y => (k _ x.2 _ y.2).trans (not_congr (or_congr (i x y) (j x y)))⟩
  cross := by
    rintro _ _ ⟨a,i⟩ ⟨b,j⟩
    obtain ⟨c,k⟩ := h.cross a b
    refine ⟨c,fun x y => (k _ x.2 _ y.2).trans ⟨?_,?_⟩⟩
    · rintro ⟨z,s,m,l⟩
      exact ⟨⟨z,s⟩,(i _ _).mp m,(j _ _).mp l⟩
    rintro ⟨z,m,l⟩
    exact ⟨z.1,z.2,(i _ _).mpr m,(j _ _).mpr l⟩

theorem images : Relations.Images (belongs r) (Named r) := by
  rintro p ⟨c,i⟩ f a
  have g : ∀ x, IsSet r x → ∀ y, IsSet r y → ∀ z, IsSet r z →
      Cell r c x y ∧ Cell r c x z → y = z := by
    rintro x s y t z u ⟨k,l⟩
    exact congrArg Subtype.val (f ⟨x,s⟩ ⟨y,t⟩ ⟨z,u⟩ ((i _ _).mp k) ((i _ _).mp l))
  obtain ⟨b,s,j⟩ := h.maps c g _ a.2
  refine ⟨⟨b,s⟩,fun y => (j _ y.2).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,t,k⟩
    exact ⟨⟨x,a.1,t⟩,t,(i _ _).mp k⟩
  rintro ⟨x,t,k⟩
  exact ⟨x.1,t,(i _ _).mpr k⟩

end Laws
end Hstar.Membership.Rows
