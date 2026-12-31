module

public import Hstar.Oracle.MembershipSyntax
public import Hstar.Oracle.SequentLogic

/-! # First-order structures with program parameters

A single program parameter supplies the carrier test and membership.
Substitution acts on this parameter and on the free variables together.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent.Graph
open Hstar.Membership
variable {U : Type} [Frame U] {n m : Nat}
local notation "B" => basis U
local notation "hd" => (Shallow.Basis.hd B)
local notation "tl" => (Shallow.Basis.tl B)
local infixr:70 " ◆ " => (Shallow.Basis.dot B)
local notation "Q" => Cell U

structure Language (V : Type) [Frame V] where
  test : V → V → Cell V
  edge : V → V → V → Cell V
  test_pull : ∀ z x t, (test z x).pull t = test ((basis V).dot z t) ((basis V).dot x t)
  edge_pull : ∀ z x y t, (edge z x y).pull t = edge ((basis V).dot z t) ((basis V).dot x t) ((basis V).dot y t)

def extend (v : Fin n → U) : Fin (n + 1) → U :=
  Fin.cases hd fun i => v i ◆ tl

def either (p q : Q) := (p.neg.meet q.neg).neg

namespace Language
variable (L : Language U)

def fresh (z : U) := L.test (z ◆ tl) hd

def read {n : Nat} (z : U) (v : Fin n → U) : Formula n → Q
  | .eq i j => Cell.eq (v i) (v j)
  | .mem i j => L.edge z (v i) (v j)
  | .neg p => (read z v p).neg
  | .and p q => (read z v p).meet (read z v q)
  | .or p q => either (read z v p) (read z v q)
  | .imp p q => arrow (read z v p) (read z v q)
  | .iff p q => (arrow (read z v p) (read z v q)).meet
      (arrow (read z v q) (read z v p))
  | .all p => (arrow (L.fresh z) (read (z ◆ tl) (extend v) p)).all
  | .ex p => (arrow (L.fresh z) (read (z ◆ tl) (extend v) p).neg).all.neg

theorem rename (z : U) (v : Fin m → U) (p : Formula n) (s : Fin n → Fin m) :
    L.read z v (p.rename s) = L.read z (v ∘ s) p := by
  have up {m n : Nat} (v : Fin m → U) (s : Fin n → Fin m) :
      extend v ∘ lift s = extend (v ∘ s) := by
    funext i
    cases i using Fin.cases <;> rfl
  induction p generalizing m z <;>
    simp only [Formula.rename,read, *,Function.comp_apply]

theorem read_pull (z : U) (v : Fin n → U) (p : Formula n) (t : U) :
    (L.read z v p).pull t = L.read (z ◆ t) (fun i => v i ◆ t) p := by
  have up {n : Nat} (v : Fin n → U) (t : U) :
      (fun i => extend v i ◆ (B).lift t) = extend (fun i => v i ◆ t) := by
    funext i
    cases i using Fin.cases with
    | zero => exact (B).fst _ _
    | succ j =>
      change ((v j ◆ tl) ◆ (B).lift t) = (v j ◆ t) ◆ tl
      rw [(B).assoc,Shallow.Basis.lift,(B).tl_push,(B).assoc]
  have tail (z t : U) : (z ◆ tl) ◆ (B).lift t = (z ◆ t) ◆ tl := by
    rw [(B).assoc,Shallow.Basis.lift,(B).tl_push,(B).assoc]
  have test (z t : U) : (L.fresh z).pull ((B).lift t) = L.fresh (z ◆ t) := by
    rw [fresh,L.test_pull,tail,show hd ◆ (B).lift t = hd from (B).fst _ _]
    rfl
  induction p generalizing z t <;>
    simp only [read,either,Cell.eq_pull,L.edge_pull,neg_pull,Cell.meet_pull,
      arrow_pull,Cell.all_pull, *]

theorem shift (z : U) (v : Fin n → U) (p : Formula n) :
    L.read (z ◆ tl) (extend v) p.shift = (L.read z v p).pull tl := by
  rw [Formula.shift,L.rename,L.read_pull]
  rfl

theorem fill (z : U) (v : Fin n → U) (p : Formula (n + 1)) (i : Fin n) :
    (L.read (z ◆ tl) (extend v) p).pull ((B).plug (v i)) = L.read z v (p.fill i) := by
  rw [Formula.fill,L.rename,L.read_pull,(B).assoc,Shallow.Basis.plug,(B).tl_push,(B).right]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => exact (B).fst _ _
  | succ j =>
    change ((v j ◆ tl) ◆ (B).push _ _) = v j
    rw [(B).assoc,(B).tl_push,(B).right]

theorem fresh_plug (z x : U) : (L.fresh z).pull ((B).plug x) = L.test z x := by
  rw [fresh,L.test_pull,(B).assoc,Shallow.Basis.plug,(B).tl_push,(B).hd_push,(B).right]

end Language
end Hstar.Observation.Completion.Reflection.Sequent.Graph
