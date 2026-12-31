module

public import Hstar.KernelQuote.BinaryMasks
import Hstar.KernelQuote.Convergence
import Hstar.KernelQuote.Reindex

/-! # One Horn comparison decides membership of a pair of literal patterns -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

open Development (spine)

theorem both_included {x y : Bits n} (a : Included x y) (b : Included y x) :
    x = y := (meaning x y).mp (le_antisymm ((order _ _).mpr a) ((order _ _).mpr b))

variable {r : Nat} (a : Fin r → Bits n) (b : Fin r → Bits m)

def query (x y : Term) : Claim :=
  .nle (both a b ▹ x ▹ y) ((upper a ▹ x).join (upper b ▹ y))

theorem binary {s : Bundle} (i : basis ⊆ s) (j : Certified s) (p : Bits n) (q : Bits m) :
    Proves s (query a b (code p) (code q)) ↔ ∃ t, a t = p ∧ b t = q := by
  constructor
  · intro d
    by_contra k
    apply d.sound j
    apply (Observation.Completion.embed_le_iff _ _).mpr
    change val (both a b) ◇ val (code p) ◇ val (code q) ≤
      val ((upper a ▹ code p).join (upper b ▹ code q))
    rw [both_le]
    intro t l r
    have e (f g : Term) : val (f.join g) = val f ⊔ val g := j_apply _ _
    rw [e]
    by_cases h : Included p (a t)
    · have z : ¬ Included q (b t) :=
        fun u => k ⟨t,both_included l h,both_included r u⟩
      exact le_sup_of_le_right (upper_hit b q t z)
    exact le_sup_of_le_left (upper_hit a p t h)
  rintro ⟨t,rfl,rfl⟩
  let xs := List.ofFn (fun k : Fin r => if k = t then Term.identity else BOT)
  have l : Proves s (.nle (read (both a b ▹ code (a t) ▹ code (b t)) t) BOT) := by
    rw [Head.exact (head i) j,read_equal _ (both_value ..),bit]
    simp [fits_iff,Included]
  have z := Proves.trans (distribute_args i (upper a ▹ code (a t)) (upper b ▹ code (b t)) xs)
      (.trans (.ap (.ap (.refl Term.j) (upper_miss a i t)) (upper_miss b i t)) (zero i))
  exact Spine.strip (Head.basic (head i)) xs (.nle l (.refl _) (.symm z))

end Table

end Hstar.KernelQuote
