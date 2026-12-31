module

public import Hstar.KernelRun.Clauses
public import Hstar.KernelRun.Control

/-! # A finite stack machine for proof checking over arbitrary Horn rules -/

@[expose] public section
namespace Hstar.KernelRun

namespace Horn

/-- Left field is a stack of tasks, right field the unused proof stream. -/
def jobs := Reg.input.left
def job := jobs.left
def more := jobs.right
def proof := Reg.input.right
def choice := proof.left.left
def data := proof.left.right
def empty := Reg.lit .leaf

def enqueue (a b l : Reg) := Reg.pair (.pair (.pair a b) empty) l

def add : List Reg → Reg
  | [] => more
  | r :: rs => .pair (.pair empty (Reg.atInput data r)) (add rs)

def attempt (c : Clause) : Block :=
  .jump (.pair (enqueue job.right (Reg.atInput data c.output) (add c.inputs)) proof.right)

def visit (s : Theory) : Block :=
  .branch proof .reject (Tape.lookup (s.map attempt) choice)

def compareTask : Block :=
  let a := job.left.left
  let b := job.left.right
  .branch a
    (.branch b (.jump (.pair more proof)) .reject)
    (.branch b .reject (.jump (.pair
      (enqueue a.left b.left (enqueue a.right b.right more)) proof)))

def loop (s : Theory) : Block :=
  .branch jobs (.branch proof .accept .reject) (.branch job.left (visit s) compareTask)

def checker (s : Theory) : Machine :=
  ⟨.pair (.pair (.pair empty Reg.input.left) empty) Reg.input.right,loop s⟩

theorem lower_add (g u w : QuotedTree) (l : List Task) (rs : List Reg) :
    Reg.get (state (.prove g :: l) (.node u w)) (add rs) =
      stack ((rs.map fun r => Task.prove (Reg.get (right u) r)) ++ l) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [add,Reg.get,ih,Reg.get,Reg.atInput_spec]
    rfl

theorem at_number (bs : List Block) (x : QuotedTree) (z : Reg) :
    Block.step x (Tape.lookup bs z) =
      Block.step x (bs[number (Reg.get x z)]?.getD .reject) := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    rw [Tape.lookup,Block.step]
    cases h : Reg.get x z with
    | leaf => rfl
    | node u v =>
      rw [ite_eq_right (fun e => nomatch e),ih, Reg.get,h]
      rfl

theorem attempt_step (c : Clause) (g u w : QuotedTree) (l : List Task) :
    Block.step (state (.prove g :: l) (.node u w)) (attempt c) =
      .resume (state (expand c g (right u) l) w) := by
  rw [attempt,Block.step,Reg.get,enqueue,Reg.get,lower_add,Reg.get,Reg.get,Reg.atInput_spec]
  rfl

theorem prove_step (s : Theory) (g u w : QuotedTree) (l : List Task) :
    Block.step (state (.prove g :: l) (.node u w)) (loop s) =
      match s[number (left u)]? with
      | none => .reject
      | some c => .resume (state (expand c g (right u) l) w) := by
  let z := state (.prove g :: l) (.node u w)
  change Block.step z (Tape.lookup (s.map attempt) choice) = _
  rw [at_number,List.getElem?_map]
  change Block.step z ((s[number (left u)]?.map attempt).getD .reject) = _
  cases s[number (left u)]? with
  | none => rfl
  | some c => exact attempt_step c g u w l

end Horn

end Hstar.KernelRun
