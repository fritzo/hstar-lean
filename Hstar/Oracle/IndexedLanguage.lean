module

public import Hstar.Oracle.FirstOrderPrograms
public import Hstar.Oracle.MembershipSyntax
public import Hstar.Oracle.FiniteConversion

/-! # Membership and an indexed stock of binary tables

Identifiers of tables also range over data. The operation sending an
identifier to a table is external to the stock. Its graph need not
belong to that stock.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership
open Formal (first second)
variable {A : Type} {n : Nat}

def box : Term := .app .c .identity

/-- The parameter is a pair of pairs. Its projections give the membership
table, stock, recognizer and one point. -/
def recognizer (o : Ops A) (z : A) := o.post first (o.post second z)
def point (o : Ops A) (z : A) := o.post second (o.post second z)
def sets (o : Ops A) (z : A) := o.post first (o.post first z)
def stock (o : Ops A) (z : A) (i : A) := o.ap (o.post second (o.post first z)) i
def row (o : Ops A) (f x : A) := o.ap (o.post .b (o.post box x)) f
def combine (o : Ops A) (x y : A) := o.ap (o.post .j x) y

def accepts (o : Ops A) (z x : A) := o.ap (recognizer o z) x = o.post box x
def relates (o : Ops A) (f x y : A) := combine o (o.post box y) (row o f x) = row o f x

abbrev Carrier (o : Ops A) (z : A) := {x // accepts o z x}
def edge (o : Ops A) (z : A) (x y : Carrier o z) := relates o (sets o z) y.val x.val
def table (o : Ops A) (z : A) (i x y : Carrier o z) := relates o (stock o z i.val) x.val y.val

def build (n : Nat) : Ops (Exp n) := ⟨.lit,.post,.ap⟩
def guard (z x : Exp n) : Form n :=
  .eq (.ap (recognizer (build n) z) x) (.post box x)
def test (f x y : Exp n) : Form n :=
  let t := row (build n) f x
  .eq (combine (build n) (.post box y) t) t

theorem guard_iff (o : Ops A) (v : Fin n → A) (z x : Exp n) :
    (guard z x).holds o v ↔ accepts o (z.run o v) (x.run o v) := Iff.rfl

theorem test_iff (o : Ops A) (v : Fin n → A) (f x y : Exp n) :
    (test f x y).holds o v ↔ relates o (f.run o v) (x.run o v) (y.run o v) := Iff.rfl

inductive Rule : ℕ → Type
  | eq {n : Nat} (x y : Fin n) : Rule n
  | mem {n : Nat} (x y : Fin n) : Rule n
  | entry {n : Nat} (i x y : Fin n) : Rule n
  | neg {n : Nat} (p : Rule n) : Rule n
  | meet {n : Nat} (p q : Rule n) : Rule n
  | all {n : Nat} (p : Rule (n + 1)) : Rule n

namespace Rule

def ex (p : Rule (n + 1)) := p.neg.all.neg
def imp (p q : Rule n) := (p.meet q.neg).neg
def either (p q : Rule n) := (p.neg.meet q.neg).neg
def iff (p q : Rule n) := (p.imp q).meet (q.imp p)

def trueAt (e : A → A → Prop) (c : A → A → A → Prop) {n : Nat} (v : Fin n → A) :
    Rule n → Prop
  | .eq i j => v i = v j
  | .mem i j => e (v i) (v j)
  | .entry i j k => c (v i) (v j) (v k)
  | .neg p => ¬ p.trueAt e c v
  | .meet p q => p.trueAt e c v ∧ q.trueAt e c v
  | .all p => ∀ x, p.trueAt e c (Fin.cases x v)

variable (e : A → A → Prop) (c : A → A → A → Prop)

theorem true_ex (v : Fin n → A) (p : Rule (n + 1)) :
    p.ex.trueAt e c v ↔ ∃ x, p.trueAt e c (Fin.cases x v) := by
  simp only [ex,trueAt,not_forall,not_not]

theorem true_imp (v : Fin n → A) (p q : Rule n) :
    (p.imp q).trueAt e c v ↔ (p.trueAt e c v → q.trueAt e c v) := by
  rw [imp,trueAt,trueAt,trueAt,not_and,not_not]

theorem true_either (v : Fin n → A) (p q : Rule n) :
    (p.either q).trueAt e c v ↔ p.trueAt e c v ∨ q.trueAt e c v := by
  rw [either,trueAt,trueAt,trueAt,trueAt,not_and_or,not_not,not_not]

theorem true_iff (v : Fin n → A) (p q : Rule n) :
    (p.iff q).trueAt e c v ↔ (p.trueAt e c v ↔ q.trueAt e c v) := by
  rw [iff,trueAt,true_imp,true_imp]
  exact iff_iff_implies_and_implies.symm

def ofFormula : {n : ℕ} → Formula n → Rule n
  | _, .eq i j => .eq i j
  | _, .mem i j => .mem i j
  | _, .neg p => (ofFormula p).neg
  | _, .and p q => (ofFormula p).meet (ofFormula q)
  | _, .or p q => (ofFormula p).either (ofFormula q)
  | _, .imp p q => (ofFormula p).imp (ofFormula q)
  | _, .iff p q => (ofFormula p).iff (ofFormula q)
  | _, .all p => (ofFormula p).all
  | _, .ex p => (ofFormula p).ex

theorem ofFormula_iff (v : Fin n → A) (p : Formula n) :
    (ofFormula p).trueAt e c v ↔ p.trueAt e v := by
  induction p <;> simp only [Formula.trueAt,ofFormula,true_ex,true_imp,true_iff,true_either,
    trueAt, *]

def compile : {n : Nat} → Rule n → Form (n + 1)
  | _, .eq x y => .eq (.var x.castSucc) (.var y.castSucc)
  | n, .mem x y => test (sets (build _) (.var (Fin.last n))) (.var y.castSucc) (.var x.castSucc)
  | n, .entry i x y => test (stock (build _) (.var (Fin.last n)) (.var i.castSucc))
      (.var x.castSucc) (.var y.castSucc)
  | _, .neg p => p.compile.neg
  | _, .meet p q => p.compile.meet q.compile
  | n, .all p => .all ((guard (.var (Fin.last (n + 1))) (.var 0)).imp p.compile)

def env (o : Ops A) (z : A) (v : Fin n → Carrier o z) :=
  Fin.snoc (α := fun _ => A) (fun i => (v i).val) z

theorem compile_iff (o : Ops A) (z : A) (v : Fin n → Carrier o z) (p : Rule n) :
    p.compile.holds o (env o z v) ↔ p.trueAt (edge o z) (table o z) v := by
  induction p with
  | eq =>
    simp only [compile,Form.holds,Exp.run,env,Fin.snoc_castSucc,trueAt,Subtype.val_inj]
  | mem =>
    simp only [compile,test_iff,sets,build,Exp.run,env,Fin.snoc_castSucc,Fin.snoc_last]
    rfl
  | entry =>
    simp only [compile,test_iff,stock,build,Exp.run,env,Fin.snoc_castSucc,Fin.snoc_last]
    rfl
  | neg _ ih => exact not_congr (ih v)
  | meet _ _ ih jh => exact and_congr (ih v) (jh v)
  | @all n p ih =>
    have k (x : Carrier o z) : (Fin.cases x.val (env o z v) : Fin (n + 2) → A) =
        env o z (Fin.cases x v) := by
      funext i
      cases i using Fin.lastCases with
      | last => rw [env,env,Fin.snoc_last,← Fin.succ_last,Fin.cases_succ,Fin.snoc_last]
      | cast j =>
        rw [env,env,Fin.snoc_castSucc]
        cases j using Fin.cases <;>
          simp only [Fin.snoc_castSucc,Fin.castSucc_zero,Fin.cases_zero,← Fin.succ_castSucc,
            Fin.cases_succ]
    rw [compile,Form.holds,trueAt]
    have g (x : A) : (guard (.var (Fin.last (n + 1))) (.var 0)).holds o
        (Fin.cases x (env o z v)) ↔ accepts o z x := by
      simp only [guard_iff,Exp.run,env,← Fin.succ_last,Fin.cases_succ,Fin.snoc_last,Fin.cases_zero]
    simp only [Form.holds_imp,g]
    constructor
    · intro h x
      rw [← ih,← k]
      exact h _ x.property
    intro h x hx
    rw [k ⟨x,hx⟩]
    exact (ih _).mpr (h _)

end Rule
end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
