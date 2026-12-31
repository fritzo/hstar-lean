module

import Hstar.Oracle.TraceTest
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.RelabelInternal
import Hstar.Oracle.RelabelCentralizer

/-! # A single function supplies infinitely many observable positions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)

open TraceTest (pre)

namespace Tape

/-- A right injection as an argument transformation. -/
def advance := K ○ (C •ₐ I)
def tail := C •ₐ B •ₐ advance
def head := C •ₐ I •ₐ K

def encode (z : Completion) : List Completion → Completion
  | [] => K •ₐ z
  | a :: xs => pair a (encode z xs)

theorem advance_at (t a f : Completion) : advance •ₐ t •ₐ a •ₐ f = f •ₐ t := by
  rw [advance,comp_apply,k_apply,tran_apply,identity_apply]

theorem tail_at (t i : Completion) : tail •ₐ t •ₐ i = t •ₐ (advance •ₐ i) := by
  rw [tail,pre,comp_apply]

theorem first (x t : Completion) : head •ₐ pair x t = x := by
  rw [head,tran_apply,identity_apply,Horn.pair_at,k_apply]

theorem rest (x t : Completion) : tail •ₐ pair x t = t :=
  ext_app fun i => by rw [tail_at,Horn.pair_at,advance_at]

theorem translate (z : Completion) (l : List Completion) :
    tail •ₐ encode z l = encode z l.tail := by
  cases l with
  | nil => exact ext_app fun i => by rw [tail_at,List.tail_nil,encode,k_apply,k_apply]
  | cons a l => rw [List.tail_cons,encode,rest]

theorem natural (p : Completion) : Square tail p := pre_square ..

def count (n : ℕ) := encode BOT (List.replicate n TOP)

theorem decrement (n : ℕ) : tail •ₐ count n = count (n - 1) := by
  cases n with
  | zero => exact translate BOT []
  | succ n => rw [count,List.replicate_succ,encode,rest,Nat.add_sub_cancel]; rfl

theorem observable : count 1 ≠ count 0 := by
  intro h
  have k := congrArg (app head) h
  change head •ₐ pair TOP (K •ₐ BOT) = head •ₐ (K •ₐ BOT) at k
  rw [first,head,tran_apply,identity_apply,k_apply] at k
  exact Behavior.bot_ne_top (embedding.injective k.symm)

end Tape

end Hstar.Observation.Completion.Relabel
