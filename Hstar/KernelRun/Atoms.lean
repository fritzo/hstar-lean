module

public import Hstar.KernelRun.Terms
public import Hstar.Oracle.WorkExtension

/-! # Exact tree compilation of signed program facts -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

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

end Hstar.KernelRun
