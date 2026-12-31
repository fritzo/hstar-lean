module

import Hstar.Oracle.StreamMaps
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.CantorHorn
public import Hstar.Oracle.CantorIndex
import Hstar.Oracle.BitStreams

/-! # An exact lower bound in the two-rule calculus with shared premises -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)

namespace Cantor
open StreamOrder (bit bit_separated)
open DataTerms (value value_app)
open ScottData (vk)

theorem prior {l : List Completion} (h : Checked l) {f : Completion} (j : f ∈ l)
    (k : f •ₐ BOT = BOT) :
    ∃ m : List Completion, Checked m ∧ m.length < l.length ∧
      rest f false ∈ m ∧ rest f true ∈ m := by
  induction h with
  | nil => simp at j
  | @stop l g h v ih =>
    rcases List.mem_cons.mp j with e|a
    · exact (v (e ▸ k.le)).elim
    obtain ⟨m,p,q,z⟩ := ih a
    exact ⟨m,p,Nat.lt_succ_of_lt q,z⟩
  | @split l g h u v ih =>
    rcases List.mem_cons.mp j with rfl|a
    · exact ⟨l,h,Nat.lt_succ_self _,u,v⟩
    obtain ⟨m,p,q,z⟩ := ih a
    exact ⟨m,p,Nat.lt_succ_of_lt q,z⟩

theorem two {m : List Completion} (a : constant false ∈ m) (b : constant true ∈ m) :
    2 ≤ m.length := by
  have d (i) : constant i •ₐ BOT = bit i := by
    rw [constant,value_app,vk,value,letter_at]
    rfl
  have v : constant false ≠ constant true := by
    intro e
    have w := bit_separated.injective ((d false).symm.trans
      ((congrArg (fun f => f •ₐ BOT) e).trans (d true)))
    cases w
  match m with
  | [] => simp at a
  | [x] =>
    simp only [List.mem_singleton] at a b
    exact (v (a.trans b.symm)).elim
  | _ :: _ :: _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem optimal (n : ℕ) {l : List Completion} (h : Checked l) (j : atBit n ∈ l) :
    n + 3 ≤ l.length := by
  induction n generalizing l with
  | zero =>
    obtain ⟨m,_,k,a,b⟩ := prior h j (by rw [atBit_apply,bot_apply])
    rw [immediately] at a b
    exact Nat.lt_of_le_of_lt (two a b) k
  | succ n ih =>
    obtain ⟨m,q,k,a,_⟩ := prior h j (by rw [atBit_apply,bot_apply])
    rw [forget] at a
    exact Nat.lt_of_le_of_lt (ih q a) k

end Cantor

end Hstar.Observation.Completion.Discovery
