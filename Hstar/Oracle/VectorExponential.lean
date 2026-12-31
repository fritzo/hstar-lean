module

public import Hstar.Oracle.VectorTotalApprox
public import Hstar.Oracle.VectorCapacity
public import Hstar.Oracle.VectorLiterals
import Hstar.Oracle.VectorSharing
import Hstar.Oracle.VectorTreeCost

/-! # Sharp exponential order of the worst-case Boolean vector row even with arbitrary fixed advice -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app

open Reflection.Work.Action (parts)
open StreamOrder (bit)

theorem difficult {n : ℕ} (big : 3 ≤ n) (read : Term → Completion) :
    ∃ F : Vector Bool n → Vector Bool n, ∀ t, Executes (read t) F →
      2 ^ n ≤ 2 * (parts t).card := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le big
  have p : 2 ^ (3+i) = 8 * 2 ^ i := by rw [pow_add]; rfl
  have pos : 0 < (2:ℕ) ^ i := Nat.pow_pos (by decide)
  let d := 4 * 2 ^ i - 1
  obtain ⟨F,u⟩ := hard (k := 3) (n := 3+i) (d := d) (fun a => read (unpack a))
    (by omega) (by unfold d; omega)
  refine ⟨F, fun t e => ?_⟩
  by_contra! j
  obtain ⟨a,k⟩ := packed (d := d) t (by unfold d; omega)
  exact u a (by rw [k]; exact e)

theorem worst {n : ℕ} (big : 3 ≤ n) :
    (∀ F : Vector Bool n → Vector Bool n, ∃ t : Term, Executes (value t) F ∧
      (parts t).card + 9 ≤ fixedParts.card + 10 * 2 ^ n) ∧
    (∃ F : Vector Bool n → Vector Bool n, ∀ t : Term, Executes (value t) F →
      2 ^ n ≤ 2 * (parts t).card) :=
  ⟨fun F => ⟨compile F, at_vector F, upper F⟩, difficult big value⟩

def Expensive (read : ℕ → Term → Completion) (F : Arrow Bool Bool) :=
  ∀ n, 3 ≤ n → ∀ t, Executes (read n t) (F n) → 2 ^ n ≤ 2 * (parts t).card

/-- The decoder can incorporate length-specific advice, including a completed oracle. -/
theorem simultaneous (read : ℕ → Term → Completion) : ∃ F, Expensive read F := by
  have h (n : ℕ) : ∃ G : Vector Bool n → Vector Bool n, 3 ≤ n →
      ∀ t, Executes (read n t) G → 2 ^ n ≤ 2 * (parts t).card := by
    by_cases j : 3 ≤ n
    · obtain ⟨G,k⟩ := difficult j (read n)
      exact ⟨G,fun _ => k⟩
    exact ⟨id,fun k => (j k).elim⟩
  choose F u using h
  exact ⟨F,u⟩

theorem costly_extensions (o : Completion) :
    ∃ F : Arrow Bool Bool,
      (∀ n, ∃ t : Term, Runs bit bit (value t) (extend F n)) ∧
      ∀ n, 3 ≤ n → ∀ t : Term, (∀ x, value t •ₐ o •ₐ size n •ₐ name bit x = name bit (F n x)) →
        2 ^ n ≤ 2 * (parts t).card := by
  obtain ⟨F,h⟩ := simultaneous (fun n t => value t •ₐ o •ₐ size n)
  exact ⟨F, fun n => ⟨_, extension F n⟩, h⟩

end Hstar.Observation.Completion.ScottData.LeanVec
