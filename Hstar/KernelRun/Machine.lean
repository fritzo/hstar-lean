module

public import Hstar.KernelQuote.Verifier
import Hstar.Pair.JoinObstruction

/-! # Finite tree machines and exact compilation to combinators -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open ClosedLambda
open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom
open KernelQuote

/-! ## Compiling updates of an unbounded tree register -/

/-- All operands are evaluated in the same old state. -/
inductive Reg where
  | input
  | lit (t : QuotedTree)
  | pair (a b : Reg)
  | left (t : Reg)
  | right (t : Reg)
  | branch (test zero node : Reg)
  deriving Repr

def left : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node a _ => a

def right : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node _ b => b

namespace Reg

def get (x : QuotedTree) : Reg → QuotedTree
  | .input => x
  | .lit t => t
  | .pair a b => .node (get x a) (get x b)
  | .left t => KernelRun.left (get x t)
  | .right t => KernelRun.right (get x t)
  | .branch test zero node => if get x test = .leaf then get x zero else get x node

def lower : Reg → Expr (Fin 2)
  | .input => v0
  | .lit t => .const (Term.quoteTree t)
  | .pair a b => .const .quotedNode ⋆ lower a ⋆ lower b
  | .left t => Expr.treeCase (lower t) (.const .k) v1
  | .right t => Expr.treeCase (lower t) (.const .k) v0
  | .branch test zero node =>
    Expr.treeCase (lower test) (lower zero) ((lower node).rename fun i => i.succ.succ)

theorem reads (x : QuotedTree) (e : Fin 2 → Behavior) (h : e 0 = quoteTree x) (r : Reg) :
    Algebra.eval e r.lower = quoteTree (get x r) := by
  induction r with
  | input => exact h
  | lit => rfl
  | pair a b i j =>
    rw [lower,Algebra.eval,Algebra.eval,i,j]
    rfl
  | left t i =>
    rw [lower,get]
    cases k : get x t with
    | leaf => rw [k] at i; rw [Expr.eval_treeCase_leaf _ _ _ _ i]; rfl
    | node a b => rw [k] at i; rw [Expr.eval_treeCase_node _ _ _ _ a b i]; rfl
  | right t i =>
    rw [lower,get]
    cases k : get x t with
    | leaf => rw [k] at i; rw [Expr.eval_treeCase_leaf _ _ _ _ i]; rfl
    | node a b => rw [k] at i; rw [Expr.eval_treeCase_node _ _ _ _ a b i]; rfl
  | branch t z n i j k =>
    rw [lower,get]
    cases d : get x t with
    | leaf =>
      rw [d] at i
      rw [Expr.eval_treeCase_leaf _ _ _ _ i,ite_eq_left rfl,j]
    | node a b =>
      rw [d] at i
      rw [Expr.eval_treeCase_node _ _ _ _ a b i, Algebra.eval_rename,
        ite_eq_right (fun e => nomatch e)]
      exact k

end Reg

/-! ## Exact execution of one instruction on a shared tree -/

inductive Signal where
  | accept
  | reject
  | resume (state : QuotedTree)
  deriving DecidableEq, Repr

inductive Block where
  | accept
  | reject
  | jump (state : Reg)
  | branch (test : Reg) (zero node : Block)
  deriving Repr

def Signal.result (r : Behavior) : Signal → Behavior
  | .accept => val .identity
  | .reject => ⊥
  | .resume x => r ◇ quoteTree x

namespace Block

def step (x : QuotedTree) : Block → Signal
  | .accept => .accept
  | .reject => .reject
  | .jump z => .resume (Reg.get x z)
  | .branch t z n => if Reg.get x t = .leaf then step x z else step x n

/-- The unbounded recognizer returns identity or divergence. A bounded
simulation can use the same instructions with two Boolean literals. -/
def lower (p : Block) (yes : Term := .identity) (no : Term := .bottom) : Expr (Fin 2) :=
  match p with
  | .accept => .const yes
  | .reject => .const no
  | .jump z => v1 ⋆ z.lower
  | .branch t z n =>
    Expr.treeCase t.lower (lower z yes no) ((lower n yes no).rename fun i => i.succ.succ)

def body (p : Block) : Term := Expr.closeFin p.lower.bindFin.bindFin

def program (p : Block) := Term.leastFixedPoint ▹ p.body

theorem lower_spec (x : QuotedTree) (e : Fin 2 → Behavior) (h : e 0 = quoteTree x)
    (p : Block) : Algebra.eval e p.lower = Signal.result (e 1) (step x p) := by
  induction p with
  | accept => rfl
  | reject => exact denote_bottom
  | jump z =>
    rw [lower,Algebra.eval,Reg.reads _ _ h]
    rfl
  | branch t z n i j =>
    rw [lower,step]
    have k := Reg.reads x e h t
    cases d : Reg.get x t with
    | leaf =>
      rw [d] at k
      rw [Expr.eval_treeCase_leaf _ _ _ _ k,ite_eq_left rfl,i]
    | node a b =>
      rw [d] at k
      rw [Expr.eval_treeCase_node _ _ _ _ a b k,Algebra.eval_rename,
        ite_eq_right (fun e => nomatch e)]
      exact j

theorem tick (p : Block) (r : Behavior) (x : QuotedTree) :
    val p.body ◇ r ◇ quoteTree x = Signal.result r (step x p) := by
  rw [body,Expr.denote_closeFin,Expr.eval_bindFin_apply,Expr.eval_bindFin_apply]
  exact lower_spec x _ rfl p

theorem runs (p : Block) : val p.program = fixed (val p.body) :=
  leastFixedPoint_apply (val p.body)

end Block

/-! ## An accepting trace is necessary and sufficient for non-bottom output -/

namespace Block

/-- Operational acceptance, with no bound on the length of a run. -/
inductive Accepts (p : Block) : QuotedTree → Prop where
  | stop {x} : step x p = .accept → Accepts p x
  | more {x y} : step x p = .resume y → Accepts p y → Accepts p x

def run (p : Block) : Nat → QuotedTree → Bool
  | 0, _ => false
  | n+1, x =>
    match step x p with
    | .accept => true
    | .reject => false
    | .resume y => run p n y

variable (p : Block) (x : QuotedTree)

theorem accepted : Accepts p x ↔ ∃ n, run p n x = true := by
  constructor
  · intro h
    induction h with
    | stop e => exact ⟨1,by simp [run,e]⟩
    | more e _ ih =>
      obtain ⟨n,i⟩ := ih
      exact ⟨n+1,by simp [run,e,i]⟩
  rintro ⟨n,h⟩
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rw [run] at h
    split at h
    · exact .stop (by assumption)
    · contradiction
    · exact .more (by assumption) (ih _ h)

theorem approximant (n : Nat) :
    unfold (val p.body) n ◇ quoteTree x =
      if run p n x then val .identity else ⊥ := by
  induction n generalizing x with
  | zero => simp [unfold,run,bot_apply]
  | succ n ih =>
    rw [unfold,tick,run]
    cases step x p with
    | accept => rfl
    | reject => rfl
    | resume y => exact ih y

theorem live : val p.program ◇ quoteTree x ≠ ⊥ ↔ Accepts p x := by
  rw [runs,ne_eq,← le_bot_iff,fixed_app_le_iff_unfold,not_forall,accepted]
  apply exists_congr
  intro n
  rw [approximant]
  cases run p n x <;> simp [identity_ne_bot]

theorem result (h : Accepts p x) : val p.program ◇ quoteTree x = val .identity := by
  induction h with
  | stop e => rw [runs,fixed_unfold,tick,e,Signal.result]
  | more e _ ih => rw [runs,fixed_unfold,tick,e,Signal.result,← runs,ih]

theorem failure (h : ¬ Accepts p x) : val p.program ◇ quoteTree x = ⊥ :=
  not_not.mp ((live p x).not.mpr h)

end Block

/-! ## From a finite machine to uniform proof checking and search -/

/-- The initial state may depend on the raw input. All later steps use the same block. -/
structure Machine where
  init : Reg
  loop : Block

namespace Machine

variable (m : Machine)

def Accepts (x : QuotedTree) := m.loop.Accepts (Reg.get x m.init)

def boot : Term := Expr.closeFin m.init.lower.bindFin.bindFin ▹ Term.bottom

def program := m.loop.program.comp m.boot

def check := curry m.program

theorem boot_spec (x : QuotedTree) :
    val m.boot ◇ quoteTree x = quoteTree (Reg.get x m.init) := by
  rw [boot,app_value,Expr.denote_closeFin,Expr.eval_bindFin_apply,Expr.eval_bindFin_apply]
  exact Reg.reads x _ rfl _

theorem live (x : QuotedTree) :
    val m.program ◇ quoteTree x ≠ ⊥ ↔ m.Accepts x := by
  rw [program,KernelQuote.comp_apply,boot_spec,Block.live]
  rfl

variable {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
include i j

theorem raw (x : QuotedTree) :
    Proves s (.nle (m.program ▹ Term.quoteTree x) BOT) ↔ m.Accepts x :=
  (Head.exact i j _).trans (m.live x)

theorem verify (g p : QuotedTree) :
    Proves s (.nle (m.check ▹ Term.quoteTree g ▹ Term.quoteTree p) BOT) ↔
    m.Accepts (.node g p) := by
  rw [Head.exact i j,app_value,app_value,check,curry_apply]
  exact m.live (.node g p)

theorem prove (g : QuotedTree) :
    Proves s (.nle (search m.check ▹ Term.quoteTree g) BOT) ↔
    ∃ p, m.Accepts (.node g p) := by
  simp only [search_iff i j,verify m i j]

end Machine

end Hstar.KernelRun
