module

public import Hstar.KernelQuote.Scalars
public import Hstar.KernelRun.Machine

/-! # From self-delimiting tree input to a binary tape controller -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open KernelQuote ClosedLambda

/-! ## An exact self-delimiting bit protocol for the host kernel -/

namespace Wire

/-- A leaf starts with zero. A node starts with one, followed by both children. -/
def bits : QuotedTree → List Bool
  | .leaf => [false]
  | .node a b => true :: bits a ++ bits b

def parse : Nat → List Bool → Option (QuotedTree × List Bool)
  | 0, _ | _, [] => none
  | _+1, false :: l => some (.leaf,l)
  | n+1, true :: l => do
    let (a,r) ← parse n l
    let (b,s) ← parse n r
    return (.node a b,s)

theorem parse_bits (x : QuotedTree) (n : Nat) (l : List Bool) (h : (bits x).length ≤ n) :
    parse n (bits x ++ l) = some (x,l) := by
  induction x generalizing n l with
  | leaf => cases n <;> simp_all [bits,parse]
  | node a b i j =>
    cases n with
    | zero => simp [bits] at h
    | succ n =>
      simp only [bits,List.length_cons,List.length_append] at h
      simp [bits,parse,List.append_assoc,i n (bits b ++ l) (by omega),j n l (by omega)]

theorem parse_sound {n : Nat} {l s : List Bool} {x : QuotedTree}
    (h : parse n l = some (x, s)) : l = bits x ++ s := by
  induction n generalizing l s x with
  | zero => contradiction
  | succ n ih =>
    cases l with
    | nil => contradiction
    | cons a l =>
      cases a with
      | false =>
        simp only [parse,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        rfl
      | true =>
        rw [parse] at h
        obtain ⟨⟨a,u⟩,i,k⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨b,v⟩,j,r⟩ := Option.bind_eq_some_iff.mp k
        cases Option.some.inj r
        rw [ih i,ih j]
        simp [bits]

/-- A tape reader needs no end marker, even when the blank symbol is zero. -/
theorem prefix_free {x y : QuotedTree} {u v : List Bool}
    (h : bits x ++ u = bits y ++ v) : x = y ∧ u = v := by
  let n := max (bits x).length (bits y).length
  have a := parse_bits x n u (le_max_left ..)
  rw [h,parse_bits y n v (le_max_right ..)] at a
  exact (Prod.mk.inj (Option.some.inj a.symm))

def read (l : List Bool) : Option QuotedTree := do
  let (x,[]) ← parse l.length l | none
  return x

theorem read_iff (l : List Bool) (x : QuotedTree) : read l = some x ↔ l = bits x := by
  constructor
  · intro h
    obtain ⟨⟨t,_ | ⟨_,_⟩⟩,i,k⟩ := Option.bind_eq_some_iff.mp h
    · cases Option.some.inj k
      simpa using parse_sound i
    contradiction
  rintro rfl
  have h := parse_bits x (bits x).length [] le_rfl
  rw [List.append_nil] at h
  simp [read,h]

end Wire

/-! ## Linear traversal from quoted trees to a binary machine tape -/

namespace Wire

def word := boolean.list.put

def cons (b : Bool) := Term.quotedNode ▹ Term.quoteTree (boolean.put b)

theorem cons_apply (b : Bool) (l : List Bool) :
    val (cons b) ◇ quoteTree (word l) = quoteTree (word (b :: l)) := rfl

/-- Prepend the left subtree to the right subtree and the old tail. -/
def branch := Expr.closeFin
  (.const (cons true) ⋆ (v3 ⋆ v1 ⋆ (v3 ⋆ v0 ⋆ v2))).bindFin.bindFin.bindFin.bindFin

def walk := Expr.closeFin
  (v1 ⋆ (.const (cons false) ⋆ v0) ⋆ (.const branch ⋆ v2 ⋆ v0)).bindFin.bindFin.bindFin

def writer := Term.leastFixedPoint ▹ walk

def tape := Expr.closeFin (.const writer ⋆ v0 ⋆ .const .k).bindFin

theorem branch_apply (r z x y : Behavior) : val branch ◇ r ◇ z ◇ x ◇ y =
    val (cons true) ◇ (r ◇ x ◇ (r ◇ y ◇ z)) := by
  simp only [branch,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem walk_apply (r t z : Behavior) :
    val walk ◇ r ◇ t ◇ z = t ◇ (val (cons false) ◇ z) ◇ (val branch ◇ r ◇ z) := by
  simp only [walk,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem writer_apply (x : QuotedTree) (l : List Bool) :
    val writer ◇ quoteTree x ◇ quoteTree (word l) = quoteTree (word (bits x ++ l)) := by
  have r : val writer = fixed (val walk) := leastFixedPoint_apply (val walk)
  induction x generalizing l with
  | leaf =>
    rw [r,fixed_unfold,walk_apply,quotedLeaf_apply,cons_apply]
    rfl
  | node a b i j =>
    rw [r,fixed_unfold,walk_apply,quoteTree_node_apply,branch_apply,← r,j,i,cons_apply]
    simp [bits]

theorem tape_apply (x : QuotedTree) :
    val tape ◇ quoteTree x = quoteTree (word (bits x)) := by
  have h (a : Behavior) : val tape ◇ a = val writer ◇ a ◇ quoteTree (word []) := by
    simp only [tape,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  rw [h,writer_apply,List.append_nil]

end Wire

/-! ## Finite control, a binary alphabet and an unbounded tape -/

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

/-! ## Compiler correctness for every finite binary tape controller -/

namespace Tape
variable {n : Nat}

def lookup : List Block → Reg → Block
  | [], _ => .reject
  | b :: bs, test => .branch test b (lookup bs test.right)

theorem lookup_index (bs : List Block) (k : Nat) (x : QuotedTree) (z : Reg)
    (e : Reg.get x z = TreeCode.nat k) :
    Block.step x (lookup bs z) = Block.step x (bs[k]?.getD .reject) := by
  induction bs generalizing k z with
  | nil => rfl
  | cons b bs ih =>
    rw [lookup,Block.step,e]
    cases k with
    | zero => rfl
    | succ k => exact ih k z.right (by rw [Reg.get,e]; rfl)

namespace Controller

variable (d : Controller n)

def block := lookup (List.ofFn (dispatch d)) (.left .input)

def machine : Machine :=
  ⟨.pair (.lit (TreeCode.nat d.start.val)) (.pair (.lit .leaf) .input),d.block⟩

theorem one (i : Fin n) (t : Cells) :
    Block.step (config i t) d.block = signal t (d.action i t.seen) := by
  rw [block,lookup_index _ i.val _ _ rfl]
  simpa [List.getElem?_ofFn] using dispatch_step d i t

theorem simulates (i : Fin n) (t : Cells) :
    d.block.Accepts (config i t) ↔ Hits d i t := by
  constructor
  · intro h
    generalize e : config i t = x at h
    induction h generalizing i t with
    | stop a =>
      rw [← e,one] at a
      cases w : d.action i t.seen with
      | stop b =>
        rw [w] at a
        cases b
        · contradiction
        exact .stop w
      | go b dir j => rw [w] at a; contradiction
    | more a _ ih =>
      rw [← e,one] at a
      cases w : d.action i t.seen with
      | stop b => rw [w] at a; cases b <;> contradiction
      | go b dir j =>
        rw [w,signal] at a
        exact .go w (ih _ _ (Signal.resume.inj a))
  intro h
  induction h with
  | stop e => exact .stop (by rw [one,e]; rfl)
  | go e _ ih => exact .more (by rw [one,e]; rfl) ih

theorem machine_iff (l : List Bool) :
    d.machine.Accepts (Wire.word l) ↔ d.Accepts l :=
  d.simulates d.start ⟨[],l⟩

end Controller
end Tape

end Hstar.KernelRun
