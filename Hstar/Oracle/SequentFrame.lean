module

public import Hstar.Oracle.ShallowLogic

/-! # Conditional reflection over a program algebra

A cell contains exactly a rank and a program. Its meet with a second
cell uses one binary program fixed by their ranks. No substitution
equation specific to that program is needed.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow

class Frame (U : Type) where
  b : Basis U
  merge : ℕ → ℕ → U
  drop : ∀ x y, b.sub (b.dot b.k x) y = x
  beta : ∀ x, b.sub (b.dot (b.ap b.unc x) b.tl) b.hd = b.dot x (b.push b.hd b.tl)

abbrev basis (U : Type) [Frame U] := Frame.b (U := U)

structure Cell (U : Type) where
  rank : ℕ
  body : U

variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "BOT" => Basis.ap B K (Basis.bot B)
local notation "TOP" => Basis.ap B K (Basis.top B)
local notation "comp" => (Basis.dot B)

def repack (U : Type) [Frame U] :=
  let b := basis U
  b.push b.hd b.tl

namespace Cell

def eq (x y : U) : Cell U := ⟨0,(B).push x y⟩
def neg (p : Cell U) : Cell U := ⟨p.rank + 1,comp K p.body⟩
def all (p : Cell U) : Cell U := ⟨p.neg.rank + 1,(B).ap (B).unc p.neg.body⟩
def pull (p : Cell U) (t : U) : Cell U := ⟨p.rank,comp p.body t⟩
def meet (p q : Cell U) : Cell U :=
  ⟨max p.rank q.rank,(B).bin (Frame.merge p.rank q.rank) p.body q.body⟩

theorem pull_pull (p : Cell U) (t u : U) : (p.pull t).pull u = p.pull (comp t u) := by
  simp only [pull,(B).assoc]

theorem eq_pull (x y t : U) : (eq x y).pull t = eq (comp x t) (comp y t) := by
  simp only [pull,eq,(B).push_dot]

theorem meet_pull (p q : Cell U) (t : U) :
    (p.meet q).pull t = (p.pull t).meet (q.pull t) := by
  simp only [pull,meet,(B).bin_dot]

theorem all_pull (p : Cell U) (t : U) : p.all.pull t = (p.pull ((B).lift t)).all := by
  simp only [pull,all,neg,(B).under,(B).assoc,Basis.lift,Basis.push,Basis.hd,Basis.tl]

end Cell

def trivialQ (U : Type) [Frame U] :=
  let b := basis U
  Cell.eq (b.ap b.k b.bot) (b.ap b.k b.bot)
def absurdQ (U : Type) [Frame U] :=
  let b := basis U
  Cell.eq (b.ap b.k b.bot) (b.ap b.k b.top)

local notation "unit" => trivialQ U
local notation "fail" => absurdQ U
local notation "pack" => repack U
local notation "Q" => Cell U


def challenge (n : ℕ) (f : U) : Q := ⟨n,(B).sub (comp f tl) hd⟩

theorem pull_id (p : Q) : p.pull I = p := by simp only [Cell.pull,(B).right]
theorem fail_pull (t : U) : (fail).pull t = fail := by
  rw [absurdQ,Cell.eq_pull,(B).constant,(B).constant]
theorem unit_pull (t : U) : (unit).pull t = unit := by rw [trivialQ,Cell.eq_pull,(B).constant]
theorem neg_pull (p : Q) (t : U) : p.neg.pull t = (p.pull t).neg := by
  simp only [Cell.pull,Cell.neg,(B).assoc]

theorem challenge_neg (p : Q) : challenge p.rank (comp K p.body) = p.pull tl := by
  simp only [challenge,Cell.pull,(B).assoc,Frame.drop]

theorem challenge_all (p : Q) : challenge p.neg.rank p.all.body = (p.pull pack).neg := by
  rw [← neg_pull]
  simp only [challenge,Cell.all,Frame.beta,Cell.pull,repack]

/-- The last rule only concerns equations, the other ranks follow
from the challenge rules. -/
structure Core (r : Q → Q → Prop) : Prop where
  refl : ∀ p, r p p
  trans : ∀ {p q t}, r p q → r q t → r p t
  pull : ∀ {p q}, r p q → ∀ x, r (p.pull x) (q.pull x)
  left : ∀ p q : Q, r (p.meet q) p
  right : ∀ p q : Q, r (p.meet q) q
  pair : ∀ {p q t}, r p q → r p t → r p (q.meet t)
  fresh : ∀ p n f, r p ⟨n+1,f⟩ ↔ r ((p.pull tl).meet (challenge n f)) fail
  equation : ∀ f, r (Cell.neg (Cell.neg ⟨0,f⟩)) ⟨0,f⟩

end Hstar.Observation.Completion.Reflection.Sequent
