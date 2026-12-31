module

import Hstar.Oracle.StreamMaps
public import Hstar.Oracle.BitStreams
public import Hstar.Oracle.LeanVectorValues

/-! # Counting the distinct Boolean vector operations a finite language can represent -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app

open StreamOrder (bit bit_separated)

variable {n : ℕ}

def Executes (f : Completion) (F : Vector Bool n → Vector Bool n) :=
  ∀ x, f •ₐ name bit x = name bit (F x)

theorem unique {f : Completion} {F G : Vector Bool n → Vector Bool n}
    (h : Executes f F) (k : Executes f G) : F = G := by
  funext x
  exact faithful bit_separated.injective ((h x).symm.trans (k x))

def asVector (n : ℕ) : (Fin n → Bool) ≃ Vector Bool n where
  toFun := Vector.ofFn
  invFun v i := v[i]
  left_inv f := by funext i; simp
  right_inv v := by ext i; simp

theorem capacity {ι : Type*} [Fintype ι] (eval : ι → Completion)
    (h : ∀ F : Vector Bool n → Vector Bool n, ∃ i, Executes (eval i) F) :
    (2^n)^(2^n) ≤ Fintype.card ι := by
  let inst := Fintype.ofEquiv (Fin n → Bool) (asVector n)
  choose compile spec using h
  have inj : Function.Injective compile := by
    intro F G e
    have t := spec F
    rw [e] at t
    exact unique t (spec G)
  have k := Fintype.card_le_of_injective compile inj
  rw [Fintype.card_fun,← Fintype.card_congr (asVector n)] at k
  simpa using k

theorem three_bits (eval : Fin 65536 → Completion) :
    ∃ F : Vector Bool 3 → Vector Bool 3, ∀ i, ¬ Executes (eval i) F := by
  by_contra! h
  have k := capacity eval h
  rw [Fintype.card_fin] at k
  exact (by decide : ¬ (2^3)^(2^3) ≤ (65536 : ℕ)) k

end Hstar.Observation.Completion.ScottData.LeanVec
