module

public import Hstar.Oracle.CantorPrefixes
public import Hstar.Oracle.DataTerms

/-! # Finite syntax for every input required by the compactness certificate -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery.Cantor
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "P" => Term.pair
local notation "R" => (Term.app Term.k Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

open Streams (initial stream)
open PiNat (mem_cylinder_iff)

def letter (a : Bool) : Term := if a then K else R

theorem letter_at (a : Bool) : Algebra.denote (letter a) = Streams.bit a := by
  cases a <;> rfl

def code (s : ℕ → Bool) : ℕ → Term
  | 0 => Term.bottom
  | n + 1 => P ▹ letter (s 0) ▹ code (s ∘ Nat.succ) n

theorem correct (s : ℕ → Bool) (n : ℕ) : Algebra.denote (code s n) = initial s n := by
  induction n generalizing s with
  | zero => exact embedding.injective DataTerms.value_bot
  | succ n ih =>
    apply Algebra.ext
    intro x
    rw [code,initial]
    calc
      _ = Behavior.app (Behavior.app x (Algebra.denote (letter (s 0))))
          (Algebra.denote (code (s ∘ Nat.succ) n)) := Algebra.pair_apply ..
      _ = _ := by rw [letter_at,ih]; exact (Cuts.push_apply ..).symm

def pad {n : ℕ} (v : Fin n → Bool) (i : ℕ) := if h : i < n then v ⟨i,h⟩ else false
def word {n : ℕ} (v : Fin n → Bool) : Term := code (pad v) n

theorem represented (s : ℕ → Bool) (n : ℕ) :
    value (word (n := n) (fun i => s i.val)) = approx s n := by
  rw [word,value,correct]
  apply same
  intro i k
  simp [pad,k]

theorem certificate (f : Completion) :
    (∀ s, f •ₐ stream s ≠ BOT) ↔ ∃ n, ∀ v : Fin n → Bool, f •ₐ value (word v) ≠ BOT := by
  rw [finite_depth]
  refine exists_congr fun n => ⟨?_,?_⟩
  · intro k v
    rw [word,value,correct]
    exact k _
  intro k s
  rw [← represented s n]
  exact k _

end Hstar.Observation.Completion.Discovery.Cantor
