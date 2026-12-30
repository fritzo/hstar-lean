module

public import Hstar.Oracle.FlatClauses
public import Hstar.Oracle.FlatCompile
import Hstar.Oracle.FlatRead

/-! # Replaying the unranked rules in any closed unary predicate
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Raw
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet Program)
open UnaryHorn (Closed)
variable {a : Alphabet} {op : Term}
local notation "U" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "eqn" => Shallow.Basis.atom B
local notation "allQ" => Shallow.Basis.all B
local notation "F" => Flat.failure (Syntax a)
local notation "I" => Shallow.Basis.i B
variable {h : Unit → Program (tags a) → Prop}

def relation (h : Unit → Program (tags a) → Prop) (p q : U) := h () (conj p q)
local notation "r" => relation h
def assign (xs : List U) (i : ℕ) : Program (tags a) := xs[i]?.getD I

variable (d : Closed (rules a op) h)
include d

theorem fire (l : Label) (xs : List U) :
    (rule (Loop.stream a).observer op l).Step h (assign xs) :=
  d _ (List.mem_map_of_mem (listed l)) _

theorem pullback {p q : U} (i : r p q) (t : U) : r (comp p t) (comp q t) :=
  fire d .pull [p,q,t] i

theorem sets : Collect r (data a) (member a op) :=
  by
    intro p i
    have j := fire d .collect [p]
    rw [step_collect (a := a) (h := h) (op := op) (assign [p])] at j
    rw [show assign [p] 0 = p from rfl] at j
    exact j i

omit d

/-- All clauses except comprehension are independent of the chosen carrier. -/
def Shared (observer op : Term) (h : Unit → Program (tags a) → Prop) :=
  ∀ l, l ≠ Label.collect → ∀ ρ, (rule observer op l).Step h ρ

/-- The purely logical clauses, independent of either existence or induction. -/
def Logical (observer op : Term) (h : Unit → Program (tags a) → Prop) :=
  ∀ l, l ≠ Label.collect → l ≠ Label.fixed → ∀ ρ, (rule observer op l).Step h ρ

namespace Logical
variable {o : Term} (c : Logical o op h)
include c

theorem use (l : Label) (e : l ≠ .collect) (f : l ≠ .fixed) (xs : List U) :
    (rule o op l).Step h (assign xs) := c l e f _

theorem pullback {p q : U} (i : r p q) (t : U) : r (comp p t) (comp q t) :=
  c.use .pull (by decide) (by decide) [p,q,t] i

theorem test (x y : U) : r (eqn x y) (eqn x y) := by
  have t : r (eqn hd tl) (eqn hd tl) := c.use .test (by decide) (by decide) [] trivial
  have u := pullback c t (conj x y)
  rwa [(B).atom_dot,(B).hd_push,(B).tl_push] at u

theorem fresh (p q : U) :
    r p (allQ q) ↔ r (conj (comp p tl) (comp q (repack U))) F :=
  ⟨c.use .elim (by decide) (by decide) [p,q],c.use .intro (by decide) (by decide) [p,q]⟩

theorem identity {p : U} (i : r p p) (x : U) : r p (eqn x x) := by
  have j : r F F := test c _ _
  have t : r p (allQ F) := by
    apply (fresh c _ _).mpr
    rw [show comp F (repack U) = F by
      rw [Flat.failure,(B).atom_dot,(B).constant,(B).constant]]
    exact c.use .right (by decide) (by decide) [comp p tl,F] ⟨pullback c i tl,j⟩
  have l : r (allQ F) (eqn I I) := c.use .identity (by decide) (by decide) [] trivial
  have k := pullback c l x
  have u (w : U) : comp F w = F := by
    rw [Flat.failure,(B).atom_dot,(B).constant,(B).constant]
  rw [(B).all_dot,u,(B).atom_dot,(B).left] at k
  exact c.use .trans (by decide) (by decide) [p,allQ F,eqn x x] ⟨t,k⟩

theorem logic : Rules r where
  test := test c
  trans {p q t} i j := c.use .trans (by decide) (by decide) [p,q,t] ⟨i,j⟩
  pull := pullback c
  left {p q} i j := c.use .left (by decide) (by decide) [p,q] ⟨i,j⟩
  right {p q} i j := c.use .right (by decide) (by decide) [p,q] ⟨i,j⟩
  meet {p q t} i j := c.use .meet (by decide) (by decide) [p,q,t] ⟨i,j⟩
  freshOn _ _ := fresh c _ _
  fresh := fresh c
  form {p} i := c.use .form (by decide) (by decide) [p] i
  stable {p} i := c.use .stable (by decide) (by decide) [p] i
  identity := identity c
  replace {p} i := c.use .replace (by decide) (by decide) [p] i

end Logical

namespace Shared
variable {o : Term} (c : Shared o op h)
include c

theorem use (l : Label) (e : l ≠ .collect) (xs : List U) :
    (rule o op l).Step h (assign xs) := c l e _

theorem fixedPoint : FixRespect.Plain B r (term a .leastFixedPoint) :=
  fun p u v f i => c.use .fixed (by decide) [p,u,v,f] i

theorem logic : Rules r :=
  Logical.logic (o := o) (op := op) (h := h) (fun l i _ => c l i)

end Shared

include d

theorem shared : Shared (Loop.stream a).observer op h :=
  fun l _ => d _ (List.mem_map_of_mem (listed l))

theorem replay : Theory a op r :=
  ⟨(shared d).logic,sets d,(shared d).fixedPoint⟩

end Raw
end Flat

end Hstar.Observation.Completion.Reflection
