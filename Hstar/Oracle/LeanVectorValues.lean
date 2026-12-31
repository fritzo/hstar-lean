module

public import Hstar.Oracle.VectorLength
import Hstar.Oracle.PresentedVectors

/-! # Exact range and faithfulness on Lean vectors at every index -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)

universe u
variable {α : Type u} {n : ℕ} {e : α → Completion}

def name (e : α → Completion) (v : Vector α n) := encode (v.toList.map e)

theorem decode (e : α → Completion) (xs : List Completion)
    (ok : ∀ x ∈ xs, x ∈ Set.range e) : ∃ ys, List.map e ys = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨a,rfl⟩ := ok.1
    obtain ⟨ys,rfl⟩ := ih ok.2
    exact ⟨a :: ys,rfl⟩

theorem image (e : α → Completion) (n : ℕ) :
    vectors (Set.range e) (size n) = Set.range (name (n := n) e) := by
  ext x
  rw [vector_iff]
  constructor
  · rintro ⟨xs,h,k,rfl⟩
    obtain ⟨ys,rfl⟩ := decode e xs h
    rw [List.length_map] at k
    exact ⟨⟨ys.toArray,by rw [List.size_toArray,k]⟩,by simp [name]⟩
  rintro ⟨v,rfl⟩
  refine ⟨v.toList.map e,?_,by simp,rfl⟩
  intro a i
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp i
  exact ⟨y,rfl⟩

theorem cancel (h : Function.Injective e) (l m : List α)
    (k : l.length = m.length) (v : encode (l.map e) = encode (m.map e)) : l = m := by
  induction l generalizing m with
  | nil => simpa using k.symm
  | cons a l ih =>
    cases m with
    | nil => simp at k
    | cons b m =>
      simp only [List.map_cons,encode,same] at v
      rw [h v.1,ih m (Nat.succ.inj k) v.2]

theorem faithful (h : Function.Injective e) : Function.Injective (name (n := n) e) := by
  intro l m v
  exact Vector.toList_inj.mp (cancel h _ _ (by simp) v)

end Hstar.Observation.Completion.ScottData.LeanVec
