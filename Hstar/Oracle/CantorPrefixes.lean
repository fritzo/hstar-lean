module

import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.Streams
public import Mathlib.Topology.MetricSpace.PiNat

/-! # Everywhere live on canonical binary streams has a finite depth witness -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)

namespace Cantor
open Streams (initial stream initial_mono)
open PiNat (cylinder mem_cylinder_iff)

def approx (s : ℕ → Bool) (n : ℕ) := embed (initial s n)

theorem same {s t : ℕ → Bool} {n : ℕ} (h : t ∈ cylinder s n) :
    approx s n = approx t n := by
  rw [mem_cylinder_iff] at h
  apply congrArg embed
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [initial,initial,h 0 (Nat.zero_lt_succ _)]
    rw [ih (s := s ∘ Nat.succ) (t := t ∘ Nat.succ)
      (fun i k => h _ (Nat.succ_lt_succ k))]

theorem grows (s : ℕ → Bool) : Monotone (approx s) :=
  fun _ _ i => (embed_le_iff _ _).mpr (initial_mono s i)

def passes (f : Completion) (n : ℕ) := {s : ℕ → Bool | f •ₐ approx s n ≠ BOT}

theorem opens (f : Completion) (n : ℕ) : IsOpen (passes f n) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro s h
  refine ⟨cylinder s n,?_,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
  intro t j
  change f •ₐ approx t n ≠ BOT
  rwa [← same j]

theorem finite_depth (f : Completion) :
    (∀ s, f •ₐ stream s ≠ BOT) ↔ ∃ n, ∀ s, f •ₐ approx s n ≠ BOT := by
  constructor
  · intro v
    apply isCompact_univ.elim_directed_cover (passes f) (opens f) _ _ |>.imp
    · exact fun _ j s => j (Set.mem_univ s)
    · intro s _
      apply Set.mem_iUnion.mpr
      by_contra! m
      apply v s
      exact le_antisymm (app_chain _ _ (grows s) _ fun n =>
        (not_ne_iff.mp (m n)).le) (embed_bot_le _)
    apply Monotone.directed_le
    intro i j k s h e
    exact h (le_antisymm ((app_mono le_rfl (grows s k)).trans_eq e) (embed_bot_le _))
  rintro ⟨n,j⟩ s e
  exact j s (le_antisymm ((app_mono le_rfl (le_iSup (approx s) n)).trans_eq e)
    (embed_bot_le _))

end Cantor

end Hstar.Observation.Completion.Discovery
