module

public import Hstar.Oracle.SequentFrame
import Hstar.Oracle.SequentLogic

/-! # Equality and non-uniform witnesses
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "comp" => (Basis.dot B)
local notation "unit" => trivialQ U
local notation "pack" => repack U
local notation "Q" => Cell U

def fst (U : Type) [Frame U] :=
  let b := basis U
  b.dot b.hd b.hd
def snd (U : Type) [Frame U] :=
  let b := basis U
  b.dot b.tl b.hd
def keep (x : U) := (B).push x tl

structure Logic (r : Q → Q → Prop) : Prop extends Core r where
  identity : ∀ p x, r p (Cell.eq x x)
  replace : ∀ p : Q, r ((Cell.eq (fst U) (snd U)).meet (p.pull (keep (snd U))))
    (p.pull (keep (fst U)))

namespace Logic
variable {r : Cell U → Cell U → Prop} (c : Logic r) {p q : Cell U} {x y : U}
include c

theorem truth (p : Q) : r p unit := c.identity _ _

theorem substitute (x y : U) (p : Q) :
    r ((Cell.eq x y).meet (p.pull ((B).plug y))) (p.pull ((B).plug x)) := by
  have h := c.pull (c.replace p) ((B).push ((B).push x y) I)
  simp only [Cell.meet_pull,Cell.eq_pull,Cell.pull_pull,fst,snd,keep,(B).push_dot,(B).assoc,
    (B).hd_push,(B).tl_push] at h
  exact h

theorem replaceIn (h : r p (Cell.eq x y)) (k : r p (q.pull ((B).plug y))) :
    r p (q.pull ((B).plug x)) := c.trans (c.pair h k) (c.substitute _ _ _)

theorem congruence (h : r p (Cell.eq x y)) (f : U) :
    r p (Cell.eq (comp f x) (comp f y)) := by
  let q := Cell.eq (comp f hd) (comp (comp f y) tl)
  have e (u : U) : q.pull ((B).plug u) = Cell.eq (comp f u) (comp f y) := by
    change (Cell.eq _ _).pull ((B).push u I) = _
    rw [Cell.eq_pull,(B).assoc,(B).hd_push,(B).assoc,(B).tl_push,(B).right]
  rw [← e]
  apply c.replaceIn h
  rw [e]
  exact c.identity _ _

end Logic

def existsArg (a : Q) := a.neg.all.neg

/-- A rule with one premise and one conclusion. The test sees an
actual pair. The conclusion only sees its second field. -/
def Covers (r : Q → Q → Prop) (a : Q) :=
  ∀ p : Q, r (a.pull pack) (p.pull tl) → r unit p

variable {r : Cell U → Cell U → Prop} {p q a : Cell U}

theorem Core.witness (c : Core r) (a : Q) :
    r (a.pull pack) ((existsArg a).pull tl) := by
  rw [existsArg,neg_pull,c.negation]
  have k := (c.universal _ _).mp (c.refl a.neg.all)
  rw [neg_pull] at k
  exact c.trans (c.pair (c.trans (c.right _ _) k) (c.left _ _)) (c.clash _)

theorem Core.forget (c : Core r) (h : r (a.pull pack) (p.pull tl)) :
    r (existsArg a) p := by
  have k := c.contra h
  rw [← neg_pull,← neg_pull,← c.universal] at k
  exact c.trans (c.contra k) (c.stable _)

theorem covers_iff (c : Core r) (a : Q) : Covers r a ↔ r unit (existsArg a) :=
  ⟨fun h => h _ (c.witness a), fun h _ e => c.trans h (c.forget e)⟩

end Hstar.Observation.Completion.Reflection.Sequent
