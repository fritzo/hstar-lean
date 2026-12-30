module

public import Hstar.Oracle.RankFoldProduct
public import Hstar.Oracle.SeededFused

/-! # Thirteen proof clauses with no table

Each constructor is one Horn clause after expanding `Marked`, `Product`
and `Check`. Here we use the two clauses for `Count` and the existing
conversion relation. Both directions of the translation concern all keys.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Sequent LocalData Board
open Board.Unary (key Closed)
open Reflection.Finite (Alphabet Program)
open Reflection.Seeded
variable (a : Alphabet)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "F" => Entry.key (send (absurdQ (Program (tags a))))
local notation "I" => Shallow.Basis.i (Sequent.basis (Program (tags a)))
local notation "N" => term a (normal a)

variable (accept : Program (tags a) → Prop)

inductive Proof : U → Prop where
  | refl (p : Entry (tags a)) : Marked accept p.index → Proof (tuple p.key p.key)
  | trans {x y z} : Proof (tuple x y) → Proof (tuple y z) → Proof (tuple x z)
  | pull {p q : Entry (tags a)} : Proof (tuple p.key q.key) → ∀ x,
      Proof (tuple (p.pull x).key (q.pull x).key)
  | left {p q v : Entry (tags a)} : Product accept p q v → Proof (tuple v.key p.key)
  | right {p q v : Entry (tags a)} : Product accept p q v → Proof (tuple v.key q.key)
  | pair {p q u w : Entry (tags a)} : Product accept q u w →
      Proof (tuple p.key q.key) → Proof (tuple p.key u.key) → Proof (tuple p.key w.key)
  | intro {p w : Entry (tags a)} {m x} : Product accept (p.pull (B).tl) (demand m x) w →
      Proof (tuple w.key F) → Proof (tuple p.key (succKey m x))
  | elim {p w : Entry (tags a)} {m x} : Product accept (p.pull (B).tl) (demand m x) w →
      Proof (tuple p.key (succKey m x)) → Proof (tuple w.key F)
  | equation (x : U) : Proof (key (Cell.neg (Cell.neg ⟨0,x⟩)) ⟨0,x⟩)
  | identity : Proof (key (absurdQ U).neg (Cell.eq I I))
  | replace {p v : Entry (tags a)} :
      Product accept (send (Cell.eq (Sequent.fst U) (Sequent.snd U))) (p.pull (keep (Sequent.snd U))) v →
      Proof (tuple v.key (p.pull (keep (Sequent.fst U))).key)
  | collect {q v : Entry (tags a)} : Check accept (send (guardQ a)) q v → Proof (tuple (denial v).key F)
  | close {p w : Entry (tags a)} {f g u : U} :
      Product accept (p.pull (B).tl) (input a f) w →
      (B).sub u ((B).dot N f) = (B).dot N g →
      Proof (tuple w.key (send (test g)).key) → Proof (tuple p.key (Fused.result a f u).key)

variable {a} {x : Program (tags a)} (h : Computes (tags a)) (v : (tags a).Valid)
include h v

theorem closed : Closed (Fused.theory a) (Proof a Count) where
  refl p m := .refl p ((marked_iff h v _).mpr m)
  trans := Proof.trans
  pull := Proof.pull
  left u := .left ((product_iff h v ..).mpr u)
  right u := .right ((product_iff h v ..).mpr u)
  pair u := .pair ((product_iff h v ..).mpr u)
  intro u := .intro ((product_iff h v ..).mpr u)
  elim u := .elim ((product_iff h v ..).mpr u)
  equation := Proof.equation
  identity := .identity
  replace u := .replace ((product_iff h v ..).mpr u)
  collect u := .collect ((check_iff h v ..).mpr u)
  given i := Fin.elim0 i

theorem proof_iff : Proof a Count x ↔ Fused.Proof a x := by
  constructor
  · intro d
    have c := Fused.closed a
    induction d with
    | refl p m => exact c.refl p ((marked_iff h v _).mp m)
    | trans _ _ i j => exact .trans i j
    | @pull p q _ y i => exact .pull (p := p) (q := q) i y
    | left u => exact c.left ((product_iff h v ..).mp u)
    | right u => exact c.right ((product_iff h v ..).mp u)
    | @pair p _ _ _ u _ _ i j => exact .pair (p := p) ((product_iff h v ..).mp u) i j
    | intro u _ i => exact .intro ((product_iff h v ..).mp u) i
    | elim u _ i => exact .elim ((product_iff h v ..).mp u) i
    | equation y => exact c.equation y
    | identity => exact c.identity
    | replace u => exact c.replace ((product_iff h v ..).mp u)
    | collect u => exact c.collect ((check_iff h v ..).mp u)
    | close u e _ i => exact .close ((product_iff h v ..).mp u) e i
  intro d
  induction d with
  | base b => exact (closed h v).contains b
  | trans _ _ i j => exact .trans i j
  | @pull p q _ y i => exact .pull (p := p) (q := q) i y
  | @pair p _ _ _ u _ _ i j => exact .pair (p := p) ((product_iff h v ..).mpr u) i j
  | intro u _ i => exact .intro ((product_iff h v ..).mpr u) i
  | elim u _ i => exact .elim ((product_iff h v ..).mpr u) i
  | close u e _ i => exact .close ((product_iff h v ..).mpr u) e i

end Hstar.Observation.Completion.Reflection.RankFold
