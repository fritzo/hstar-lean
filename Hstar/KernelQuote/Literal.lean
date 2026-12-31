module

public import Hstar.KernelQuote.Dispatch
import Hstar.Pair.JoinObstruction
public import Hstar.KernelQuote.HeadRules
import Hstar.KernelQuote.Convergence

/-! # A finite translation whose semantic and provable equalities coincide -/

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

variable {n : Nat} (p q : Fin n → Bool)

def read (t : Term) (i : Fin n) : Term :=
  dispatch t (fun j => if j = i then .identity else BOT)

theorem bit (i : Fin n) : val (read (code p) i) ≠ ⊥ ↔ p i = true := by
  rw [read,ne_eq,← le_bot_iff,dispatch_le]
  constructor
  · intro h
    by_contra e
    apply h
    intro j k
    rw [ite_eq_right (show j ≠ i from fun d => e (d ▸ k)),denote_bottom]
  intro h u
  have r := u i h
  rw [ite_eq_left rfl] at r
  exact identity_ne_bot (le_bot_iff.mp r)

theorem order : val (code p) ≤ val (code q) ↔ ∀ i, p i = true → q i = true := by
  constructor
  · intro h i e
    apply (bit q i).mp
    intro k
    apply (bit p i).mpr e
    unfold read dispatch at k ⊢
    rw [spine_value] at k ⊢
    exact le_bot_iff.mp ((applyList_mono h _).trans k.le)
  intro h
  have u (r : Fin n → Bool) (z : Behavior) :
      val (code r) ≤ z ↔ ∀ i, r i = true → val (projection i) ≤ z := by
    simpa only [code,applyList,List.mem_finRange,true_implies] using
      choices_le r projection (List.finRange n) [] z
  rw [u]
  exact fun i k => (u q _).mp le_rfl i (h i k)

theorem meaning : val (code p) = val (code q) ↔ p = q := by
  rw [le_antisymm_iff,order,order]
  refine ⟨fun h => funext fun i => ?_,fun h => by subst q; simp⟩
  have k := h.1 i
  have l := h.2 i
  cases hp : p i <;> cases hq : q i <;> simp_all

variable {s : Bundle}

theorem proved (j : Certified s) : Proves s (.eq (code p) (code q)) ↔ p = q := by
  constructor
  · intro e
    exact (meaning p q).mp (Observation.Completion.embedding.injective (e.sound j))
  rintro rfl
  exact .refl _

theorem check (i : Head.rules ⊆ s) (j : Certified s) (k : Fin n) :
    Proves s (.nle (read (code p) k) BOT) ↔ p k = true :=
  (Head.exact i j _).trans (bit p k)

end Table

end Hstar.KernelQuote
