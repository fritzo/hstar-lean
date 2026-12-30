module

public import Hstar.Oracle.ClassLaws

/-! # Finite closure conditions for relations on sets

Each relation is named by a class of ordered pairs. The clauses use
only equality and membership, including for image and projection.
-/

@[expose] public section
namespace Hstar.Membership.Classes

variable {n : Nat}

def pack (z x y : Fin n) : Formula n :=
  .ex (.ex (.and (pair 1 x.succ.succ x.succ.succ)
    (.and (pair 0 x.succ.succ y.succ.succ) (pair z.succ.succ 1 0))))

def hit (c x y : Fin n) := someIn c (pack 0 x.succ y.succ)
def allSets (p : Formula (n + 1)) : Formula n := .all (.imp (small 0) p)
def someSet (p : Formula (n + 1)) : Formula n := .ex (.and (small 0) p)

def binary (p : Formula (n + 3)) : Formula n :=
  .ex (allSets (allSets (.iff (hit 2 1 0) p)))

def functional (c : Fin n) :=
  allSets (someSet (.and (hit c.succ.succ 1 0)
    (allSets (.imp (hit c.succ.succ.succ 2 0) (.eq 0 1)))))

def projections : Sentence :=
  .ex (.ex (.and (functional 1) (.and (functional 0)
    (allSets (allSets (someSet (.and (hit 4 0 2) (hit 3 0 1))))))))

def images : Sentence :=
  .all (allSets (.imp
    (every 0 (allSets (allSets (.imp (.and (hit 4 2 1) (hit 4 2 0)) (.eq 1 0)))))
    (someSet (allSets (.iff (.mem 0 1) (someIn 2 (hit 4 0 1)))))))

def limit : Sentence :=
  someSet (.and (someIn 0 (.all (.neg (.mem 0 1))))
    (every 0 (someIn 1 (defines 0 (.or (.mem 0 2) (.eq 0 2))))))

def ops : List Sentence :=
  [binary (.eq 1 0), binary (.mem 1 0), allSets (binary (.eq 3 0)),
   .all (binary (.neg (hit 3 1 0))), .all (binary (hit 3 0 1)),
   .all (.all (binary (.and (hit 4 1 0) (hit 3 1 0)))),
   .all (.all (binary (someSet (.and (hit 5 2 0) (hit 4 0 1))))),
   projections, images, limit]

def relational := withChoice ++ ops

universe u
variable {α : Type u} (r : α → α → Prop)

def Packed (z x y : α) := ∃ a b, Pair r a x x ∧ Pair r b x y ∧ Pair r z a b
def Hit (c x y : α) := ∃ z, r z c ∧ Packed r z x y
def Binary (p : α → α → Prop) :=
  ∃ c, ∀ x, IsSet r x → ∀ y, IsSet r y → (Hit r c x y ↔ p x y)
def Functional (c : α) :=
  ∀ x, IsSet r x → ∃ y, IsSet r y ∧ Hit r c x y ∧ ∀ z, IsSet r z → Hit r c x z → z = y

def Images :=
  ∀ c a, IsSet r a →
    (∀ x, r x a → ∀ y, IsSet r y → ∀ z, IsSet r z → Hit r c x y ∧ Hit r c x z → y = z) →
      ∃ b, IsSet r b ∧ ∀ y, IsSet r y → (r y b ↔ ∃ x, r x a ∧ Hit r c x y)

def Limit :=
  ∃ a, IsSet r a ∧ (∃ e, r e a ∧ ∀ x, ¬r x e) ∧
    ∀ x, r x a → ∃ y, r y a ∧ Has r y (fun z => r z x ∨ z = x)

structure Operations : Prop where
  eq : Binary r Eq
  mem : Binary r r
  constant : ∀ x, IsSet r x → Binary r (fun _ y => x = y)
  neg : ∀ a, Binary r (fun x y => ¬Hit r a x y)
  converse : ∀ a, Binary r (fun x y => Hit r a y x)
  meet : ∀ a b, Binary r (fun x y => Hit r a x y ∧ Hit r b x y)
  comp : ∀ a b, Binary r (fun x y => ∃ z, IsSet r z ∧ Hit r a x z ∧ Hit r b z y)
  split : ∃ a b, Functional r a ∧ Functional r b ∧
    ∀ x, IsSet r x → ∀ y, IsSet r y → ∃ z, IsSet r z ∧ Hit r a z x ∧ Hit r b z y
  images : Images r
  limit : Limit r

theorem ops_iff : models r ops ↔ Operations r := by
  simp only [models,ops,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j⟩
  intro h
  exact ⟨h.eq,h.mem,h.constant,h.neg,h.converse,h.meet,h.comp,h.split,h.images,h.limit⟩

theorem relational_iff : models r relational ↔ (Choice r ∧ Laws r) ∧ Operations r := by
  rw [← ops_iff,← withChoice_iff]
  exact List.forall_mem_append

end Hstar.Membership.Classes
