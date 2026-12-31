module

public import Hstar.KernelRun.Compiler

/-! # Nameless program patterns and duplicate signed premises -/

@[expose] public section
namespace Hstar.KernelRun

open Horn
local infixl:70 " ▹ " => Term.app
open Observation.Completion.Reflection.Work

/-! ## Substitution and total raw decoding for open combinator terms -/

namespace Native

export KernelQuote.Transport (applyCode code)

def param (i : Nat) : QuotedTree := .node (.node .leaf .leaf) (.node (TreeCode.nat i) .leaf)

/-- Even a malformed substitution denotes terms. No parsing assumption enters soundness. -/
def read (σ : Nat → Term) : QuotedTree → Term
  | .leaf => .s
  | .node .leaf .leaf => .k
  | .node .leaf (.node ..) => .j
  | .node (.node f x) .leaf => read σ f ▹ read σ x
  | .node (.node ..) (.node i _) => σ (number i)

theorem read_code (σ : Nat → Term) (x : Term) : read σ (code x) = x := by
  induction x <;> simp_all [code,applyCode,read]

theorem read_param (σ : Nat → Term) (i : Nat) : read σ (param i) = σ i := by
  rw [param,read,number_nat]

def slot : Nat → Reg
  | 0 => Reg.input.left
  | i+1 => Reg.atInput Reg.input.right (slot i)

def pack : Nat → (Nat → QuotedTree) → QuotedTree
  | 0, _ => .leaf
  | n+1, f => .node (f 0) (pack n (fun i => f (i+1)))

theorem slot_pack (f : Nat → QuotedTree) {i n : Nat} (h : i < n) :
    Reg.get (pack n f) (slot i) = f i := by
  induction i generalizing f n with
  | zero => cases n with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ n => rfl
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n =>
      rw [slot,Reg.atInput_spec]
      exact ih (fun i => f (i+1)) (Nat.lt_of_succ_lt_succ h)

abbrev Open := Expr Nat

def lower : Open → Reg
  | .var i => slot i
  | .const t => .lit (code t)
  | .app f x => .pair (.pair (lower f) (lower x)) (.lit .leaf)

def assignment (σ : Nat → Term) (d : QuotedTree) (i : Nat) :=
  read σ (Reg.get d (slot i))

theorem read_lower (σ : Nat → Term) (d : QuotedTree) (e : Open) :
    read σ (Reg.get d (lower e)) = e.eval (assignment σ d) := by
  induction e with
  | var => rfl
  | const => exact read_code ..
  | app f x i j => simp only [lower,Reg.get,read,Expr.eval,i,j]

def size : Open → Nat
  | .var i => i+1
  | .const _ => 0
  | .app f x => max (size f) (size x)

theorem lower_pack (σ : Nat → Term) (e : Open) {n : Nat} (h : size e ≤ n) :
    Reg.get (pack n (code ∘ σ)) (lower e) = code (e.eval σ) := by
  induction e with
  | var i => exact slot_pack _ h
  | const => rfl
  | app f x i j =>
    obtain ⟨a,b⟩ := max_le_iff.mp h
    simp only [lower,Reg.get,i a,j b,Expr.eval,code,applyCode]

end Native

/-! ## Exact tree compilation of signed program facts -/

namespace Native

def tag : Tag → Nat
  | .proof => 0
  | .form => 1
  | .valid => 2
  | .strict => 3
  | .closure => 4
  | .unique => 5

def untag : Nat → Tag
  | 0 => .proof
  | 1 => .form
  | 2 => .valid
  | 3 => .strict
  | 4 => .closure
  | _ => .unique

theorem untag_tag (k : Tag) : untag (tag k) = k := by cases k <;> rfl

inductive Atom where
  | eq (x y : Open)
  | le (x y : Open)
  | nle (x y : Open)
  | yes (k : Tag) (x : Open)
  | no (k : Tag) (x : Open)
  deriving DecidableEq, Repr

def Atom.eval (σ : Nat → Term) : Atom → Claim
  | .eq x y => .eq (x.eval σ) (y.eval σ)
  | .le x y => .le (x.eval σ) (y.eval σ)
  | .nle x y => .nle (x.eval σ) (y.eval σ)
  | .yes k x => .yes k (x.eval σ)
  | .no k x => .no k (x.eval σ)

def Atom.width : Atom → Nat
  | .eq x y | .le x y | .nle x y => max (size x) (size y)
  | .yes _ x | .no _ x => size x

def binary (n : Nat) (x y : QuotedTree) := QuotedTree.node (TreeCode.nat n) (.node x y)

def fact : Claim → QuotedTree
  | .eq x y => binary 0 (code x) (code y)
  | .le x y => binary 1 (code x) (code y)
  | .nle x y => binary 2 (code x) (code y)
  | .yes k x => binary 3 (TreeCode.nat (tag k)) (code x)
  | .no k x => binary 4 (TreeCode.nat (tag k)) (code x)

def parse (σ : Nat → Term) (t : QuotedTree) : Claim :=
  let x := left (right t)
  let y := right (right t)
  match number (left t) with
  | 0 => .eq (read σ x) (read σ y)
  | 1 => .le (read σ x) (read σ y)
  | 2 => .nle (read σ x) (read σ y)
  | 3 => .yes (untag (number x)) (read σ y)
  | _ => .no (untag (number x)) (read σ y)

theorem parse_fact (σ : Nat → Term) (p : Claim) : parse σ (fact p) = p := by
  cases p <;> simp [parse,fact,binary,left,right,number_nat,read_code,untag_tag]

def assemble (n : Nat) (x y : Reg) := Reg.pair (.lit (TreeCode.nat n)) (.pair x y)

def Atom.reg : Atom → Reg
  | .eq x y => assemble 0 (lower x) (lower y)
  | .le x y => assemble 1 (lower x) (lower y)
  | .nle x y => assemble 2 (lower x) (lower y)
  | .yes k x => assemble 3 (.lit (TreeCode.nat (tag k))) (lower x)
  | .no k x => assemble 4 (.lit (TreeCode.nat (tag k))) (lower x)

theorem Atom.parse_reg (σ : Nat → Term) (d : QuotedTree) (a : Atom) :
    parse σ (Reg.get d a.reg) = a.eval (assignment σ d) := by
  cases a <;> simp [parse,reg,Reg.get,assemble,eval,left,right,number_nat,read_lower,untag_tag]

theorem Atom.reg_pack (σ : Nat → Term) (a : Atom) {n : Nat} (h : a.width ≤ n) :
    Reg.get (pack n (code ∘ σ)) a.reg = fact (a.eval σ) := by
  cases a with
  | eq x y | le x y | nle x y =>
    obtain ⟨i,j⟩ := max_le_iff.mp h
    simp only [reg,assemble,Reg.get,eval,fact,binary,lower_pack σ x i,lower_pack σ y j]
  | yes k x | no k x =>
    simp only [reg,assemble,Reg.get,eval,fact,binary,lower_pack σ x h]

def Atom.flip : Atom → Atom
  | .eq x y => .eq x y
  | .le x y => .nle x y
  | .nle x y => .le x y
  | .yes k x => .no k x
  | .no k x => .yes k x

def Atom.signed : Atom → Bool
  | .eq .. => false
  | _ => true

theorem Atom.flipped (a : Atom) (σ : Nat → Term) (h : a.signed = true) :
    Opposite (a.eval σ) (a.flip.eval σ) := by
  cases a <;> first | contradiction | constructor

theorem Atom.inverse (a : Atom) (σ : Nat → Term) {q : Claim} (h : Opposite (a.eval σ) q) :
    a.signed = true ∧ a.flip.eval σ = q := by
  cases a <;> simp only [eval] at h <;> cases h <;> exact ⟨rfl,rfl⟩

end Native

/-! ## Duplicate premises under signed contraposition -/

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
