module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteSequent
import Hstar.Oracle.FiniteMeaning

/-! # Program labels for levels and binary facts
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open Shallow.Basis (concrete)
open DataTerms (value curry)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)


def mark (x : U) := ap (code a .k) x
def origin (a : Alphabet) := code a .identity

def stage (a : Alphabet) : ℕ → Program a
  | 0 => origin a
  | n+1 => mark (stage a n)

def tuple (x y : U) := (B).push x y

theorem tuple_eq (x y u v : U) : tuple x y = tuple u v ↔ x = u ∧ y = v := by
  constructor
  · intro e
    have l := congrArg ((B).dot (B).hd) e
    have r := congrArg ((B).dot (B).tl) e
    simp only [tuple,(B).hd_push,(B).tl_push] at l r
    exact ⟨l,r⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem stage_injective (h : a.Valid) : Function.Injective (stage a) := by
  have i : run h (stage a 0) = I := rfl
  have m (n : ℕ) : run h (stage a (n+1)) = app K (run h (stage a n)) :=
    run_ap h (code a .k) (stage a n)
  have ne (n : ℕ) (e : run h (stage a 0) = run h (stage a (n+1))) : False := by
    have b := congrArg (fun f => app f BOT) e
    have t := congrArg (fun f => app f TOP) e
    simp only [i,m,identity_apply,k_apply] at b t
    exact Behavior.bot_ne_top (embedding.injective (b.trans t.symm))
  suffices Function.Injective (fun n => run h (stage a n)) from fun _ _ e => this (congrArg _ e)
  intro n
  induction n with
  | zero =>
    rintro (_|n) e
    · rfl
    exact (ne n e).elim
  | succ n ih =>
    rintro (_|k) e
    · exact (ne n e.symm).elim
    have t := congrArg (fun f => app f BOT) e
    simp only [m,k_apply] at t
    exact congrArg Nat.succ (ih t)

/-- Only a unary predicate and ordinary program application. -/
inductive Level : U → Prop where
  | zero : Level (origin a)
  | step {x} : Level x → Level (mark x)

theorem level (a : Alphabet) (n : ℕ) : Level (stage a n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .step ih

theorem Level.read {x : U} (h : Level x) : ∃ n, x = stage a n := by
  induction h with
  | zero => exact ⟨0,rfl⟩
  | step _ i =>
    obtain ⟨n,rfl⟩ := i
    exact ⟨n+1,rfl⟩

end Hstar.Observation.Completion.Reflection.Board
