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

theorem test (x y : U) : r (eqn x y) (eqn x y) := by
  have t : r (eqn hd tl) (eqn hd tl) := fire d .test [] trivial
  have u := pullback d t (conj x y)
  rwa [(B).atom_dot,(B).hd_push,(B).tl_push] at u

theorem fresh (p q : U) :
    r p (allQ q) ↔ r (conj (comp p tl) (comp q (repack U))) F :=
  ⟨fire d .elim [p,q],fire d .intro [p,q]⟩

theorem identity {p : U} (i : r p p) (x : U) : r p (eqn x x) := by
  have j : r F F := test d _ _
  have t : r p (allQ F) := by
    apply (fresh d _ _).mpr
    rw [show comp F (repack U) = F by
      rw [Flat.failure,(B).atom_dot,(B).constant,(B).constant]]
    exact fire d .right [comp p tl,F] ⟨pullback d i tl,j⟩
  have l : r (allQ F) (eqn I I) := fire d .identity [] trivial
  have k := pullback d l x
  have u (w : U) : comp F w = F := by
    rw [Flat.failure,(B).atom_dot,(B).constant,(B).constant]
  rw [(B).all_dot,u,(B).atom_dot,(B).left] at k
  exact fire d .trans [p,allQ F,eqn x x] ⟨t,k⟩

theorem sets : Collect r (data a) (member a op) :=
  by
    intro p i
    have j := fire d .collect [p]
    rw [step_collect (a := a) (h := h) (op := op) (assign [p])] at j
    rw [show assign [p] 0 = p from rfl] at j
    exact j i

theorem fixedPoint : FixRespect.Plain B r (term a .leastFixedPoint) :=
  fun p u v f i => fire d .fixed [p,u,v,f] i

theorem replay : Theory a op r where
  test := test d
  trans {p q t} i j := fire d .trans [p,q,t] ⟨i,j⟩
  pull := pullback d
  left {p q} i j := fire d .left [p,q] ⟨i,j⟩
  right {p q} i j := fire d .right [p,q] ⟨i,j⟩
  meet {p q t} i j := fire d .meet [p,q,t] ⟨i,j⟩
  fresh := fresh d
  form {p} i := fire d .form [p] i
  stable {p} i := fire d .stable [p] i
  identity := identity d
  replace {p} i := fire d .replace [p] i
  sets := sets d
  fixed := fixedPoint d

end Raw

end Flat

end Hstar.Observation.Completion.Reflection
