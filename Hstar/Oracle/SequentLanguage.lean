module

public import Hstar.Oracle.SequentEquality
public import Hstar.Oracle.QueryCalculus
public import Hstar.Oracle.SequentLogic

/-! # Induction, coverage and a program presentation by equations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "BOT" => Basis.ap B K (Basis.bot B)
local notation "comp" => (Basis.dot B)
local notation "unit" => trivialQ U
local notation "fail" => absurdQ U
local notation "Q" => Cell U

open Power (Base Ctx)

def guardFor (d : Q) : Base → Q
  | .num => d
  | .sets => unit

def context (d : Q) : Ctx → Q
  | [] => unit
  | t :: Γ => ((guardFor d t).pull hd).meet ((context d Γ).pull tl)

variable (d : Cell U)

def language : Language B (Cell U) where
  eq := Cell.eq
  imp := arrow
  meet := Cell.meet
  bind a := bound (guardFor d a)
  pull := Cell.pull
  action := Cell.pull_pull
  eq_pull := Cell.eq_pull
  imp_pull := arrow_pull
  meet_pull := Cell.meet_pull
  bind_pull a p t := bound_pull (guardFor d a) p t

local notation "L" => language d

def zeros (x p : U) := Cell.eq ((B).sub p x) BOT

def iffQuery (p q : Q) := (arrow p q).meet (arrow q p)

def agreement (d q : Q) :=
  bound d (iffQuery (zeros hd (comp hd tl)) (q.pull ((B).lift tl)))

def Collection (r : Q → Q → Prop) (d : Q) :=
  ∀ q, Covers r (agreement d q)

theorem absurd_eq : (L).absurd = fail := rfl

theorem mem_eq (x p : U) : (L).mem x p = zeros x p := rfl

theorem collect_eq (q : Q) :
    (L).collect q = arrow (bound unit (arrow (agreement d q) fail)) fail := by
  rw [Language.collect,Language.someArg,Language.neg,Language.neg,Language.equiv,
    mem_eq,absurd_eq]
  rfl

namespace Logic
variable {r : Cell U → Cell U → Prop} (c : Logic r)
include c

theorem negate (p q : Q) : r p (arrow q fail) ↔ r p q.neg := by
  rw [c.residuate,c.negation]

theorem collect_iff (q : Q) :
    r unit ((L).collect q) ↔ Covers r (agreement d q) := by
  rw [collect_eq,c.negate,covers_iff c.toCore,existsArg]
  have both (p : Q) :
      r p (bound unit (arrow (agreement d q) fail)) ↔ r p (agreement d q).neg.all := by
    rw [c.limit,c.universal,unit_pull,arrow_pull,fail_pull,c.negate,neg_pull]
    exact ⟨fun h => c.trans (c.pair (c.refl _) (c.truth _)) h,
      fun h => c.trans (c.left _ _) h⟩
  exact ⟨fun h => c.trans h (c.contra ((both _).mpr (c.refl _))),
    fun h => c.trans h (c.contra ((both _).mp (c.refl _)))⟩

end Logic

def start (U : Type) [Frame U] :=
  let b := basis U
  b.plug b.zeroT
def advance (U : Type) [Frame U] :=
  let b := basis U
  b.push (b.dot b.inr b.hd) b.tl
def extend (d p : Q) := (d.pull hd).meet (p.pull tl)
def test (p : U) := zeros hd (comp p tl)
def step (d : Q) (f : U) := bound d (arrow (test f) (test I))

def Total (r : Q → Q → Prop) (d : Q) (f : U) :=
  r (step d f) (bound d (test I))

def Cases (r : Q → Q → Prop) (d : Q) :=
  ∀ p q : Q, r p (q.pull (start U)) → r (extend d p) (q.pull (advance U)) → r p (bound d q)

structure Growth (r : Q → Q → Prop) (d : Q) : Prop where
  seed : r unit (d.pull (B).zeroT)
  next : r d (d.pull (B).inr)

structure Constructors (r : Q → Q → Prop) (d : Q) : Prop extends Growth r d where
  cases : Cases r d

/-- Only equations on programs are required. The tag separates
constructors and the retraction cancels the second constructor. -/
structure Recursion (b : Basis U) where
  fold : U
  prev : U
  tag : U
  back : U
  iter : Iterates b fold
  tagSeed : b.dot tag b.zeroT = b.ap b.k b.bot
  tagNext : b.dot tag b.inr = b.ap b.k b.top
  cancel : b.dot back b.inr = b.i
  previous :
    b.sub (b.dot prev b.tl) (b.dot b.inr b.hd) = b.sub (b.dot b.i b.tl) b.hd
  seed : ∀ f a x, b.bin (b.foldWith fold f a) x b.zeroT = b.dot f x
  next : ∀ f a x y, let u := b.foldWith fold f a
                   b.bin u x (b.succT y) = b.bin a (b.bin u x y) x

end Hstar.Observation.Completion.Reflection.Sequent
