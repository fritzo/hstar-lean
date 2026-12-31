module

public import Hstar.Oracle.SequentFrame

/-! # First-order formulas over programs

Closed constants, unary actions and pointwise application are separate
operations. This keeps track of exactly which laws have been established
in a syntactic algebra. Variables are de Bruijn indices.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder

structure Ops (A : Type) where
  const : Term → A
  post : Term → A → A
  ap : A → A → A

inductive Exp (n : Nat) where
  | var (i : Fin n)
  | lit (t : Term)
  | post (t : Term) (x : Exp n)
  | ap (x y : Exp n)

inductive Form : Nat → Type where
  | eq {n} (x y : Exp n) : Form n
  | neg {n} (p : Form n) : Form n
  | meet {n} (p q : Form n) : Form n
  | all {n} (p : Form (n + 1)) : Form n

variable {A : Type} {n : Nat}
def Exp.run (o : Ops A) (v : Fin n → A) : Exp n → A
  | .var i => v i
  | .lit t => o.const t
  | .post t x => o.post t (x.run o v)
  | .ap x y => o.ap (x.run o v) (y.run o v)

namespace Form
def holds (o : Ops A) {n : Nat} (v : Fin n → A) : Form n → Prop
  | .eq x y => x.run o v = y.run o v
  | .neg p => ¬ p.holds o v
  | .meet p q => p.holds o v ∧ q.holds o v
  | .all p => ∀ x, p.holds o (Fin.cases x v)

def ex (p : Form (n + 1)) := p.neg.all.neg
def imp (p q : Form n) := (p.meet q.neg).neg
def either (p q : Form n) := (p.neg.meet q.neg).neg
def iff (p q : Form n) := (p.imp q).meet (q.imp p)

theorem holds_ex (o : Ops A) (v : Fin n → A) (p : Form (n + 1)) :
    p.ex.holds o v ↔ ∃ x, p.holds o (Fin.cases x v) := by
  simp only [ex,holds,not_forall,not_not]

theorem holds_imp (o : Ops A) (v : Fin n → A) (p q : Form n) :
    (p.imp q).holds o v ↔ (p.holds o v → q.holds o v) := by
  rw [imp,holds,holds,holds,not_and,not_not]

theorem holds_either (o : Ops A) (v : Fin n → A) (p q : Form n) :
    (p.either q).holds o v ↔ p.holds o v ∨ q.holds o v := by
  rw [either,holds,holds,holds,holds,not_and_or,not_not,not_not]

theorem holds_iff (o : Ops A) (v : Fin n → A) (p q : Form n) :
    (p.iff q).holds o v ↔ (p.holds o v ↔ q.holds o v) := by
  rw [iff,holds,holds_imp,holds_imp]
  exact iff_iff_implies_and_implies.symm
end Form

open Sequent
variable {U : Type} [Frame U] (lit : Term → U)
local notation "B" => basis U
local notation "hd" => (Shallow.Basis.hd B)
local notation "tl" => (Shallow.Basis.tl B)
local infixr:70 " ◆ " => (Shallow.Basis.dot B)

def sections : Ops U :=
  ⟨fun t => (B).ap (B).k (lit t),fun t x => lit t ◆ x,(B).sub⟩

theorem Exp.pull (x : Exp n) (v : Fin n → U) (t : U) :
    x.run (sections lit) v ◆ t = x.run (sections lit) (fun i => v i ◆ t) := by
  induction x with
  | var => rfl
  | lit => exact (B).constant _ _
  | post _ _ ih => rw [run,run]; exact ((B).assoc ..).trans (congrArg _ ih)
  | ap _ _ ih jh => rw [run,run]; exact ((B).distribute ..).trans (congrArg₂ _ ih jh)

def extend (v : Fin n → U) : Fin (n + 1) → U :=
  Fin.cases hd fun i => v i ◆ tl

def Form.read {n : Nat} (v : Fin n → U) : Form n → Cell U
  | .eq x y => Cell.eq (x.run (sections lit) v) (y.run (sections lit) v)
  | .neg p => (read v p).neg
  | .meet p q => (read v p).meet (read v q)
  | .all p => (read (extend v) p).all

theorem Form.pull (p : Form n) (v : Fin n → U) (t : U) :
    (p.read lit v).pull t = p.read lit (fun i => v i ◆ t) := by
  induction p generalizing t with
  | eq => rw [read,read,Cell.eq_pull,Exp.pull,Exp.pull]
  | neg _ ih => rw [read,read,neg_pull,ih]
  | meet _ _ ih jh => rw [read,read,Cell.meet_pull,ih,jh]
  | all _ ih =>
    rw [read,read,Cell.all_pull,ih]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => exact (B).fst _ _
    | succ i =>
      change ((v i ◆ tl) ◆ (B).lift t) = (v i ◆ t) ◆ tl
      rw [(B).assoc,Shallow.Basis.lift,(B).tl_push,(B).assoc]

theorem Form.plug (p : Form (n + 1)) (v : Fin n → U) (x : U) :
    (p.read lit (extend v)).pull ((B).plug x) = p.read lit (Fin.cases x v) := by
  rw [pull]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => exact (B).fst _ _
  | succ i =>
    change ((v i ◆ tl) ◆ (B).plug x) = v i
    rw [(B).assoc,Shallow.Basis.plug,(B).tl_push,(B).right]

end Hstar.Observation.Completion.Reflection.FirstOrder
