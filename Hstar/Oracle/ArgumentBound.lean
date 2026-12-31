module

public import Hstar.Oracle.ArgumentSpine
import Hstar.CombinatorEquations

/-! # Recovering the first argument by a family of admissible pairs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Behavior
namespace Argument
local notation "BOT" => (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "K" => raise
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => Algebra.comp
variable {f g h k p : Behavior} {m n : ℕ}
open Completion (embed)
variable {x : Completion}

def Force (h : Behavior) (x : Completion) :=
  ∀ r s : Behavior, (∀ z, r ⋅ (s ⋅ z) ≤ z) → embed (r ⋅ (h ⋅ s)) ≤ x

def Fits (h : Behavior) := ∀ y, h ⋅ (K ⋅ y) ≤ y

def read : List Behavior → Behavior
  | [] => I
  | y :: ys => read ys ◆ (C ⋅ I ⋅ y)

theorem read_at (ys : List Behavior) (y : Behavior) : read ys ⋅ y = applyList y ys := by
  induction ys generalizing y with
  | nil => exact identity_apply _
  | cons z zs ih => rw [read,comp_apply,tran_apply,identity_apply,ih,applyList]

def write (ys : List Behavior) (n : ℕ) :=
  probe ys.length n ⊔ (app (B ⋅ K))^[ys.length + (n+1)] I

def stack (ys : List Behavior) (n : ℕ) := ys ++ List.replicate (n+1) BOT

theorem retrieve (ys : List Behavior) (n : ℕ) (z : Behavior) :
    read (stack ys n) ⋅ (write ys n ⋅ z) = z := by
  rw [read_at,write,sup_app,applyList_sup,probe,const,stack,masks,pad,
    delayed _ _ _ (by simp only [List.length_append,List.length_replicate]),
    sup_eq_right.mpr _root_.bot_le]

theorem first_bound (d : Force h x) (ys ts : List Behavior) (l : ts.length = ys.length)
    (a : ∀ q, applyList (q ⋅ (f ⋅ q)) (feed ts q) ≤ applyList (h ⋅ q) ys)
    (p : Behavior) : embed (f ⋅ p) ≤ x := by
  apply probe_all ys.length
  intro n
  let s := write ys n
  let r := read (stack ys n)
  let bs : List Behavior := List.replicate (n+1) BOT
  have i := d r s (fun z => (retrieve ys n z).le)
  have e : applyList (h ⋅ s) (ys ++ bs) = r ⋅ (h ⋅ s) := (read_at ..).symm
  refine le_trans ((Completion.embed_le_iff ..).mpr ?_) i
  rw [← e,applyList_append]
  apply le_trans _ (applyList_mono (a s) bs)
  rw [← applyList_append]
  have m : probe ys.length n ≤ s := le_sup_left
  apply le_trans (app_mono (le_refl f) m)
  unfold s
  rw [write,sup_app,applyList_sup,pad,
    delayed _ _ _ (by rw [List.length_append,size,l]; exact congrArg _ (List.length_replicate ..))]
  exact le_sup_right

theorem head_cases (i : Fits h) (d : Force h x) (ys ts : List Behavior)
    (a : ∀ q, applyList q (feed ts q) ≤ applyList (h ⋅ q) ys) :
    ∃ t us, ts = t :: us ∧ (∀ p, embed (t ⋅ p) ≤ x) ∧
      ∀ p y, applyList y (feed us p) ≤ applyList y ys := by
  have l (y : Behavior) := (a (K ⋅ y)).trans (applyList_mono (i y) ys)
  have b := no_change ys ts l
  cases ts with
  | nil => simp only [List.length_nil,Nat.zero_ne_add_one] at b
  | cons t us =>
    have e := Nat.succ.inj b
    refine ⟨t,us,rfl,first_bound d ys us e a,fun p y => tail_bound ys us e ?_ y p⟩
    intro v
    have k := l v
    change applyList (K ⋅ v ⋅ (t ⋅ (K ⋅ v))) (feed us (K ⋅ v)) ≤ _ at k
    rwa [const] at k

end Argument
end Hstar.Observation.Behavior
