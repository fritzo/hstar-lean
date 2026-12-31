module

public import Hstar.KernelRun.Atoms

/-! # Duplicate premises under signed contraposition -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

/-- The exceptional fact may have multiple occurrences after substitution. -/
def goal (a : QuotedTree) := QuotedTree.node .leaf a

def except (p a : QuotedTree) := QuotedTree.node (.node p a) .leaf

def ask (a : Reg) := Reg.pair (.lit .leaf) a

def allow (p a : Reg) := Reg.pair (.pair p a) (.lit .leaf)

def evidence (a : Claim) := goal (fact a)

def GoodAt (s : Bundle) (σ : Nat → Term) (t : QuotedTree) :=
  match left t with
  | .leaf => Proves s (parse σ (right t))
  | .node p a => parse σ a = parse σ p ∨ Proves s (parse σ a)

def Respects (s : Bundle) (c : Clause) :=
  ∀ σ d, (∀ r ∈ c.inputs, GoodAt s σ (Reg.get d r)) → GoodAt s σ (Reg.get d c.output)

theorem ask_good (s : Bundle) (σ : Nat → Term) (d : QuotedTree) (a : Atom) :
    GoodAt s σ (Reg.get d (ask a.reg)) ↔ Proves s (a.eval (assignment σ d)) := by
  change Proves s (parse σ (Reg.get d a.reg)) ↔ _
  rw [Atom.parse_reg]

/-- These two clauses implement exact equality or an independent deduction. -/
def reflexive : Clause := ⟨[],allow .input .input⟩

def established : Clause :=
  ⟨[ask Reg.input.right],allow Reg.input.left Reg.input.right⟩

def exceptions := [reflexive,established]

theorem exceptions_ok (s : Bundle) {c : Clause} (i : c ∈ exceptions) : Respects s c := by
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl
  · exact fun _ _ _ => Or.inl rfl
  exact fun _ _ h => Or.inr (h _ (.head _))

theorem discharge {t : Theory} (i : exceptions ⊆ t) {p a : Claim}
    (e : a ≠ p → Derives t (evidence a)) : Derives t (except (fact p) (fact a)) := by
  by_cases h : a = p
  · subst a
    exact .fire (i (List.Mem.head _)) (fact p) (fun _ h => nomatch h)
  refine .fire (i (.tail _ (.head _))) (.node (fact p) (fact a)) ?_
  intro r m
  cases List.mem_singleton.mp m
  exact e h

inductive Item where
  | need (a : Atom)
  | unlessSame (p a : Atom)
  deriving Repr

def Item.reg : Item → Reg
  | .need a => ask a.reg
  | .unlessSame p a => allow p.reg a.reg

def Item.reads (s : Bundle) (σ : Nat → Term) : Item → Prop
  | .need a => Proves s (a.eval σ)
  | .unlessSame p a => a.eval σ = p.eval σ ∨ Proves s (a.eval σ)

def Item.width : Item → Nat
  | .need a => a.width
  | .unlessSame p a => max p.width a.width

def Item.tree (σ : Nat → Term) : Item → QuotedTree
  | .need a => evidence (a.eval σ)
  | .unlessSame p a => except (fact (p.eval σ)) (fact (a.eval σ))

theorem Item.meaning (s : Bundle) (σ : Nat → Term) (d : QuotedTree) (r : Item) :
    GoodAt s σ (Reg.get d r.reg) ↔ r.reads s (assignment σ d) := by
  cases r with
  | need a => exact ask_good ..
  | unlessSame p a =>
    change (parse σ (Reg.get d a.reg) = parse σ (Reg.get d p.reg) ∨
        Proves s (parse σ (Reg.get d a.reg))) ↔ _
    rw [Atom.parse_reg,Atom.parse_reg]
    rfl

theorem Item.put (σ : Nat → Term) (r : Item) {n : Nat} (h : r.width ≤ n) :
    Reg.get (pack n (code ∘ σ)) r.reg = r.tree σ := by
  cases r with
  | need a => simp only [reg,ask,Reg.get,a.reg_pack σ h,tree,evidence,goal]
  | unlessSame p a =>
    obtain ⟨i,j⟩ := max_le_iff.mp h
    simp only [reg,allow,Reg.get,p.reg_pack σ i,a.reg_pack σ j,tree,except]

end Native

end Hstar.KernelRun
