module

public import Hstar.Oracle.ScottListDomain
public import Hstar.Oracle.ObservationProduct
import Hstar.Oracle.CompletedOrder

/-! # Finite lists support an observer but countable products of them cannot -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local notation "I" => Term.identity
local notation "R" => (Term.app Term.k Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

open Relabel.Cover (Compact Product compact_power)
variable {X : Set Completion}

theorem stage_limit (xs : List Completion) (n : ℕ) (h : n ≤ xs.length) :
    stage n (encode xs) = BOT := by
  induction n generalizing xs with
  | zero => exact bot_apply _
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      rw [stage,iter,encode,layer_at,tag_cons,vr,vr,rest_at]
      exact ih _ (Nat.le_of_succ_le_succ h)

theorem not_compact (ne : X.Nonempty) : ¬ Compact (lists X) := by
  obtain ⟨a,m⟩ := ne
  intro c
  obtain ⟨b,j⟩ := c (iter (value (layer I R))) (by
    rintro _ ⟨xs,_,rfl⟩
    exact live (good xs).1)
  have w : encode (List.replicate b a) ∈ lists X := by
    refine ⟨_,?_,rfl⟩
    intro t i
    exact (List.mem_replicate.mp i).2.symm ▸ m
  obtain ⟨i,k,z⟩ := j _ w
  exact z (stage_limit _ i (by simpa using k))

theorem no_full {Z : Set Completion} {f : ℕ → Completion}
    (ne : X.Nonempty) (n : Z.Nonempty)
    (k : Product Z (fun _ => lists X) f) (r : Completion) :
    ¬ TraceTest.Observes Z r :=
  fun h => not_compact ne (compact_power h k n)

end Hstar.Observation.Completion.ScottData
