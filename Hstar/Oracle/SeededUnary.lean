module

public import Hstar.Oracle.SeededTerms

/-! # A unary clause for contextual order

The clause needs a single product check. Only the context can have
positive rank. The fixed domain and the two zero tests have rank zero.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Sequent
open Reflection.Finite (Alphabet Program)
open Board Board.Unary

namespace Board.Unary
variable {b : Alphabet} {n : ℕ} {t : Theory b n} {holds : Program b → Prop}

theorem Closed.core (c : Closed t holds) : Core (fun p q => holds (key p q)) where
  refl p := c.refl _ (mark_rank b p.rank)
  trans i j := c.trans i j
  pull {p q} d x := c.pull (p := send p) (q := send q) d x
  left p q := c.left (product_of p q)
  right p q := c.right (product_of p q)
  pair {p q u} i j := c.pair (p := send p) (product_of q u) i j
  fresh p m x := by
    have u := product_of (p.pull (Sequent.basis (Program b)).tl) (challenge m x)
    exact ⟨fun h => c.elim (p := send p) (m := stage b m) (x := x) u h,
      fun h => c.intro (p := send p) (m := stage b m) (x := x) u h⟩
  equation := c.equation

theorem Closed.logic (c : Closed t holds) : Logic (fun p q => holds (key p q)) where
  toCore := c.core
  identity p x := by
    let i := (Sequent.basis (Program b)).i
    have k := c.core.pull (p := (absurdQ (Program b)).neg) (q := Cell.eq i i) c.identity x
    rw [neg_pull, fail_pull, Cell.eq_pull, show i = (Sequent.basis (Program b)).i from rfl,
      (Sequent.basis (Program b)).left] at k
    exact c.core.trans ((c.core.negation _ _).mpr (c.core.right _ _)) k
  replace p := c.replace (p := send p) (product_of _ (p.pull (keep (Sequent.snd (Program b)))))

theorem Closed.collection (c : Closed t holds) :
    Collection (fun p q => holds (key p q)) t.guard := by
  intro q
  exact (c.logic.existence_iff (agreement t.guard q)).mpr
    (c.collect (q := send q) (v := send (agreement t.guard q)) (check_of t.guard q))

end Board.Unary

namespace Seeded
open LocalData Guarded.Induction
variable (a : Alphabet)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "P" => tuple (a := tags a)
local notation "F" => Entry.key (send (absurdQ (Program (tags a))))

/-- The sole initial sequent has no reference to the seed, step or domain. -/
def theory : Theory (tags a) 1 where
  guard := guardQ a
  facts _ :=
    let v := term a .closure
    let j := plus a
    (below j ((B).sub (B).hd (B).tl) (B).tl,
      Cell.eq ((B).sub ((B).dot v (B).hd) (B).tl) (B).tl)

def input (f : U) := send (((guardQ a).pull (B).hd).meet (test f))

def output (f g : U) :=
  let n := term a (normal a)
  send (below (plus a) ((B).dot n g) ((B).dot n f))

structure Rules (holds : U → Prop) : Prop extends Board.Unary.Closed (theory a) holds where
  forward {p w : Entry (tags a)} {f g : U} :
    Product P (p.pull (B).tl) (input a f) w →
    holds (tuple w.key (send (test g)).key) → holds (tuple p.key (output a f g).key)

/-- Old derivations can be reused. Only the five old clauses with proof
premises need to be closed again after a comparison. -/
inductive Proof : U → Prop where
  | base {x} : Proved (theory a) x → Proof x
  | trans {x y z} : Proof (tuple x y) → Proof (tuple y z) → Proof (tuple x z)
  | pull {p q : Entry (tags a)} : Proof (tuple p.key q.key) → ∀ x,
      Proof (tuple (p.pull x).key (q.pull x).key)
  | pair {p q u w : Entry (tags a)} : Product P q u w →
      Proof (tuple p.key q.key) → Proof (tuple p.key u.key) → Proof (tuple p.key w.key)
  | intro {p w : Entry (tags a)} {m x} : Product P (p.pull (B).tl) (demand m x) w →
      Proof (tuple w.key F) → Proof (tuple p.key (succKey m x))
  | elim {p w : Entry (tags a)} {m x} : Product P (p.pull (B).tl) (demand m x) w →
      Proof (tuple p.key (succKey m x)) → Proof (tuple w.key F)
  | forward {p w : Entry (tags a)} {f g : U} :
      Product P (p.pull (B).tl) (input a f) w →
      Proof (tuple w.key (send (test g)).key) → Proof (tuple p.key (output a f g).key)

theorem rules : Rules a (Proof a) where
  refl p m := .base (.refl p m)
  trans := Proof.trans
  pull := Proof.pull
  left u := .base (.left u)
  right u := .base (.right u)
  pair := Proof.pair
  intro := Proof.intro
  elim := Proof.elim
  equation x := .base (.equation x)
  identity := .base .identity
  replace u := .base (.replace u)
  collect u := .base (.collect u)
  given i := .base (.given i)
  forward := Proof.forward

variable {a} {holds : Program (tags a) → Prop}

theorem Rules.contains (m : Rules a holds) {x : U} (u : Proof a x) : holds x := by
  induction u with
  | base d => exact m.toClosed.contains d
  | trans _ _ i j => exact m.trans i j
  | @pull p q _ y i => exact m.pull (p := p) (q := q) i y
  | @pair p _ _ _ v _ _ i j => exact m.pair (p := p) v i j
  | intro v _ i => exact m.intro v i
  | elim v _ i => exact m.elim v i
  | forward v _ i => exact m.forward v i

theorem Rules.compare (m : Rules a holds) :
    Compare (fun p q => holds (key p q)) (guardQ a) (term a (normal a)) (plus a) := by
  intro p f g
  have v := product_of (p.pull (B).tl) (((guardQ a).pull (B).hd).meet (test f))
  exact m.forward (p := send p) (f := f) (g := g) v

end Seeded
end Hstar.Observation.Completion.Reflection
