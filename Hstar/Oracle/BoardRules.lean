module

public import Hstar.Oracle.BoardEntry

/-! # Binary Horn inference with no rank variables
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open Shallow.Basis (concrete)
open DataTerms (value curry)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

local notation "G" => guardCell a
local notation "D" => send (guardCell a)
local notation "T" => Entry.key (send (trivialQ (Program a)))
local notation "F" => Entry.key (send (absurdQ (Program a)))

def demand (n x : U) : Entry a := ⟨n,sub (dot x (B).tl) (B).hd⟩
def succKey (n x : U) := tuple (mark n) x
def atZero (x : U) : Entry a := ⟨origin a,x⟩

inductive Initial : U → U → Prop where
  | total : Initial (send (Sequent.step G (code a a.prev))).key
      (send (bound G (Sequent.test (B).i))).key

/-- Fifteen rules together with the specified initial facts. Each
entry abbreviates two variables, its key is their pointwise pair. -/
inductive Closure (facts : U → U → Prop) : U → U → Prop where
  | refl (p : Entry a) : p.Good → Closure facts p.key p.key
  | trans {x y z} : Closure facts x y → Closure facts y z → Closure facts x z
  | pull {p q : Entry a} : p.Good → q.Good → Closure facts p.key q.key → ∀ x,
      Closure facts (p.pull x).key (q.pull x).key
  | left {p q v : Entry a} : p.Good → q.Good → Conj p q v → Closure facts v.key p.key
  | right {p q v : Entry a} : p.Good → q.Good → Conj p q v → Closure facts v.key q.key
  | pair {p q t v : Entry a} : p.Good → q.Good → t.Good → Conj q t v →
      Closure facts p.key q.key → Closure facts p.key t.key → Closure facts p.key v.key
  | intro {p v : Entry a} {n x} : p.Good → Level n → Conj (p.pull (B).tl) (demand n x) v →
      Closure facts v.key F → Closure facts p.key (succKey n x)
  | elim {p v : Entry a} {n x} : p.Good → Level n → Conj (p.pull (B).tl) (demand n x) v →
      Closure facts p.key (succKey n x) → Closure facts v.key F
  | equation (x : U) : Closure facts (atZero x).neg.neg.key (atZero x).key
  | identity {p : Entry a} : p.Good → ∀ x, Closure facts p.key (send (Cell.eq x x)).key
  | replace {p v : Entry a} : p.Good →
      Conj (send (Cell.eq (Sequent.fst U) (Sequent.snd U))) (p.pull (keep (Sequent.snd U))) v →
      Closure facts v.key (p.pull (keep (Sequent.fst U))).key
  | seed : Closure facts T ((D).pull (B).zeroT).key
  | next : Closure facts (D).key ((D).pull (B).inr).key
  | cases {p q v w : Entry a} : p.Good → q.Good →
      Conj ((D).pull (B).hd) (p.pull (B).tl) v → Bound D q w →
      Closure facts p.key (q.pull (Sequent.start U)).key →
      Closure facts v.key (q.pull (advance U)).key → Closure facts p.key w.key
  | given {x y} : facts x y → Closure facts x y
  | collect {q p v : Entry a} : q.Good → p.Good → Agree D q v →
      Closure facts (v.pull (repack U)).key (p.pull (B).tl).key → Closure facts T p.key

abbrev Infer : U → U → Prop := Closure Initial

def Entails (p q : Q) := Infer (send p).key (send q).key

theorem demand_at (n : ℕ) (x : U) :
    demand (stage a n) x = send (challenge n x) := rfl

theorem succ_at (n : ℕ) (x : U) :
    succKey (stage a n) x = (send ⟨n+1,x⟩).key := rfl

end Hstar.Observation.Completion.Reflection.Board
