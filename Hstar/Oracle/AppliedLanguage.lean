module

public import Hstar.Oracle.IndexedTransfer

/-! # Reading a set as a binary program

The environment consists of the distinguished membership table and
the recognizer. No other lookup program occurs. Both membership and
table application are two applications followed by a zero test.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Hstar.Membership Hstar.Membership.Relations
open Indexed (Rule Models box build single)
namespace Applying
open Formal (first second)
variable {A : Type} {n : Nat}
local notation "BOT" => Term.bottom

def head (o : Ops A) (z : A) := o.post first z

def accepts (o : Ops A) (z x : A) := o.ap (o.post second z) x = o.post box x

abbrev Data (o : Ops A) (z : A) := {x // accepts o z x}

def zero (o : Ops A) (i x y : A) := o.ap (o.ap i x) y = o.const BOT

def edge (o : Ops A) (z : A) (x y : Data o z) := zero o (head o z) y.val x.val

def table (o : Ops A) (z : A) (i x y : Data o z) := zero o i.val x.val y.val

def guard (z x : Exp n) : Form n :=
  .eq (.ap (.post second z) x) (.post box x)

def test (i x y : Exp n) : Form n := .eq (.ap (.ap i x) y) (.lit BOT)

def compile : {n : Nat} → Rule n → Form (n + 1)
  | _, .eq x y => .eq (.var x.castSucc) (.var y.castSucc)
  | n, .mem x y => test (.post first (.var (Fin.last n))) (.var y.castSucc) (.var x.castSucc)
  | _, .entry i x y => test (.var i.castSucc) (.var x.castSucc) (.var y.castSucc)
  | _, .neg p => (compile p).neg
  | _, .meet p q => (compile p).meet (compile q)
  | n, .all p => .all ((guard (.var (Fin.last (n + 1))) (.var 0)).imp (compile p))

def env (o : Ops A) (z : A) (v : Fin n → Data o z) :=
  Fin.snoc (α := fun _ => A) (fun i => (v i).val) z

theorem compile_iff (o : Ops A) (z : A) (v : Fin n → Data o z) (p : Rule n) :
    (compile p).holds o (env o z v) ↔ p.trueAt (edge o z) (table o z) v := by
  induction p with
  | eq =>
    simp only [compile,Form.holds,Exp.run,env,Fin.snoc_castSucc,Rule.trueAt,Subtype.val_inj]
  | mem =>
    simp only [compile,test,Form.holds,Exp.run,env,Fin.snoc_castSucc,Fin.snoc_last]
    rfl
  | entry =>
    simp only [compile,test,Form.holds,Exp.run,env,Fin.snoc_castSucc]
    rfl
  | neg _ ih => exact not_congr (ih v)
  | meet _ _ ih jh => exact and_congr (ih v) (jh v)
  | @all n p ih =>
    have k (x : Data o z) : (Fin.cases x.val (env o z v) : Fin (n + 2) → A) =
        env o z (Fin.cases x v) := by
      funext i
      cases i using Fin.lastCases with
      | last => rw [env,env,Fin.snoc_last,← Fin.succ_last,Fin.cases_succ,Fin.snoc_last]
      | cast j =>
        rw [env,env,Fin.snoc_castSucc]
        cases j using Fin.cases <;>
          simp only [Fin.snoc_castSucc,Fin.castSucc_zero,Fin.cases_zero,← Fin.succ_castSucc,
            Fin.cases_succ]
    rw [compile,Form.holds,Rule.trueAt]
    have g (x : A) : (guard (.var (Fin.last (n + 1))) (.var 0)).holds o
        (Fin.cases x (env o z v)) ↔ accepts o z x := by
      simp only [guard,Form.holds,Exp.run,env,← Fin.succ_last,Fin.cases_succ,Fin.snoc_last,
        Fin.cases_zero]
      rfl
    simp only [Form.holds_imp,g]
    constructor
    · intro h x
      rw [← ih,← k]
      exact h _ x.property
    intro h x hx
    rw [k ⟨x,hx⟩]
    exact (ih _).mpr (h _)

def conditions : List (Rule 0) → Form 1
  | [] => guard (.var 0) (.post first (.var 0))
  | a :: t => (compile a).meet (conditions t)

theorem compile_closed (o : Ops A) (z : A) (p : Rule 0) :
    (compile p).holds o (single z) ↔ p.trueAt (edge o z) (table o z) Fin.elim0 := by
  rw [← compile_iff]
  have k : single z = env o z Fin.elim0 := by
    funext i
    obtain rfl := Fin.eq_zero i
    change z = env o z Fin.elim0 (Fin.last 0)
    rw [env,Fin.snoc_last]
  rw [k]

theorem conditions_iff (o : Ops A) (z : A) (t : List (Rule 0)) :
    (conditions t).holds o (single z) ↔ accepts o z (head o z) ∧ Models (edge o z) (table o z) t := by
  induction t with
  | nil =>
    simp only [conditions,Models,List.not_mem_nil,false_implies,implies_true,and_true]
    rfl
  | cons p t ih =>
    rw [conditions,Form.holds,compile_closed,ih]
    simp only [Models,List.forall_mem_cons]
    exact and_left_comm

end Applying
end Hstar.Observation.Completion.Reflection.FirstOrder
