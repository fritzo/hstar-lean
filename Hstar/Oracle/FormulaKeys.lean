module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.FirstOrderHorn

/-! # Shared combinators for repeated formula constructors

The compiler abbreviates application trees by ordinary closed programs.
All conversions hold in the open equational algebra.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Formal (push first second pointwise)
open Flat.Spell (atom deny neg)
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => Term.b
local notation "K" => Term.k
local notation "C" => Term.c
local notation "S" => Term.s
namespace Key

def pair := S ◆ (B ▹ Term.pair)
def equal := (B ▹ (B ▹ K)) ◆ pair
def bind := (B ▹ K) ◆ (B ▹ K) ◆ Reflection.Finite.unc
def negative := bind ◆ (C ▹ B ▹ second)
def universal := bind ◆ negative
def implies := (B ▹ negative) ◆ ((C ▹ B ▹ negative) ◆ pair)

variable {A : Type} [CombinatoryAlgebra A]
local notation "v(" x ")" => (Algebra.denote x : A)
open Audit (act compose)

theorem pair_at (x y : Term) : v(pair) ⬝ v(x) ⬝ v(y) = v(push x y) := by
  rw [pair,compose]
  rfl

theorem equal_at (x y : Term) : v(equal) ⬝ v(x) ⬝ v(y) = v(atom x y) := by
  rw [equal,compose,act,Algebra.b_apply,pair_at]
  rfl

theorem bind_at (p : Term) : v(bind) ⬝ v(p) = v(deny p) := by
  rw [bind,compose,compose]
  rfl

theorem neg_at (p : Term) : v(negative) ⬝ v(p) = v(neg p) := by
  rw [negative,compose,act,act,Algebra.c_apply]
  exact bind_at (A := A) (p ◆ second)

theorem all_at (p : Term) : v(universal) ⬝ v(p) = v(deny (neg p)) := by
  rw [universal,compose,neg_at,bind_at]

theorem imp_at (p q : Term) : v(implies) ⬝ v(p) ⬝ v(q) = v(neg (push p (neg q))) := by
  rw [implies,compose,act,Algebra.b_apply,compose,act,act,Algebra.c_apply,Algebra.b_apply,neg_at,pair_at,neg_at]

def pack {n : Nat} (v : Fin n → Term) : Form n → Term
  | .eq x y => equal ▹ x.run syntaxOps v ▹ y.run syntaxOps v
  | .neg (.meet p (.neg q)) => implies ▹ pack v p ▹ pack v q
  | .neg p => negative ▹ pack v p
  | .meet p q => pair ▹ pack v p ▹ pack v q
  | .all p => universal ▹ pack (fresh v) p

theorem correct {n : Nat} (v : Fin n → Term) (p : Form n) :
    (Algebra.denote (pack v p) : A) = Algebra.denote (p.spell v) := by
  induction v, p using pack.induct <;>
    simp only [pack,act,Form.spell, *,imp_at,neg_at,pair_at,equal_at,all_at]

end Key
end Hstar.Observation.Completion.Reflection.FirstOrder
