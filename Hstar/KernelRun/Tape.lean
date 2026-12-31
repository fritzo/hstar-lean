module

public import Hstar.KernelRun.Serialize
public import Hstar.KernelRun.Block
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # Finite control, a binary alphabet and an unbounded tape -/

@[expose] public section
namespace Hstar.KernelRun

open KernelQuote
namespace Tape

inductive Dir where
  | left
  | right
  | stay
  deriving Repr, DecidableEq

/-- The right stack begins with the current cell. Unstored cells read zero. -/
structure Cells where
  l : List Bool
  r : List Bool
  deriving Repr

def Cells.seen (t : Cells) := t.r.headD false

def Cells.move (t : Cells) (b : Bool) : Dir → Cells
  | .left => ⟨t.l.tail,t.l.headD false :: b :: t.r.tail⟩
  | .right => ⟨b :: t.l,t.r.tail⟩
  | .stay => ⟨t.l,b :: t.r.tail⟩

inductive Action (n : Nat) where
  | stop (answer : Bool)
  | go (write : Bool) (dir : Dir) (next : Fin n)
  deriving Repr

/-- The state table can be inspected in full. There is no transition on an entire input. -/
structure Controller (n : Nat) where
  start : Fin n
  action : Fin n → Bool → Action n

variable {n : Nat}

inductive Hits (d : Controller n) : Fin n → Cells → Prop where
  | stop {i t} : d.action i t.seen = .stop true → Hits d i t
  | go {i t b dir j} : d.action i t.seen = .go b dir j → Hits d j (t.move b dir) → Hits d i t

def Controller.Accepts (d : Controller n) (input : List Bool) :=
  Hits d d.start ⟨[],input⟩

def config (i : Fin n) (t : Cells) : QuotedTree :=
  .node (TreeCode.nat i.val) (.node (Wire.word t.l) (Wire.word t.r))

def before : Reg := .left (.right .input)

def ahead : Reg := .right (.right .input)

def push (b : Bool) (z : Reg) : Reg := .pair (.lit (boolean.put b)) z

def write (b : Bool) (j : Fin n) (d : Dir) : Reg :=
  let t := push b ahead.right
  .pair (.lit (TreeCode.nat j.val)) (match d with
    | .left => .pair before.right (.pair before.left t)
    | .right => .pair (push b before) ahead.right
    | .stay => .pair before t)

theorem write_step (i j : Fin n) (t : Cells) (b : Bool) (d : Dir) :
    Reg.get (config i t) (write b j d) = config j (t.move b d) := by
  rcases t with ⟨_ | ⟨_,_⟩,_ | ⟨_,_⟩⟩ <;> cases d <;> rfl

theorem read_step (i : Fin n) (t : Cells) :
    Reg.get (config i t) ahead.left = boolean.put t.seen := by
  rcases t with ⟨_,_ | ⟨_,_⟩⟩ <;> rfl

def issue : Action n → Block
  | .stop true => .accept
  | .stop false => .reject
  | .go b dir j => .jump (write b j dir)

def dispatch (d : Controller n) (i : Fin n) :=
  Block.branch ahead.left (issue (d.action i false)) (issue (d.action i true))

def signal (t : Cells) : Action n → Signal
  | .stop true => .accept
  | .stop false => .reject
  | .go b dir j => .resume (config j (t.move b dir))

theorem issue_step (i : Fin n) (t : Cells) (u : Action n) :
    Block.step (config i t) (issue u) = signal t u := by
  cases u with
  | stop b => cases b <;> rfl
  | go b dir j => rw [issue,Block.step,write_step]; rfl

theorem dispatch_step (d : Controller n) (i : Fin n) (t : Cells) :
    Block.step (config i t) (dispatch d i) = signal t (d.action i t.seen) := by
  rw [dispatch,Block.step,read_step]
  cases t.seen <;> exact issue_step i t _

end Tape

end Hstar.KernelRun
