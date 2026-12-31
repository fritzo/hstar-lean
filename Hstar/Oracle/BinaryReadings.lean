module

public import Hstar.Oracle.ComparisonCardinality
public import Hstar.Oracle.BitStreams
import Hstar.Oracle.CompletedOrder

/-! # Any separated binary readings have only countably many simultaneous answers -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "C" => embed (Algebra.denote Term.c)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

namespace Cover
open StreamOrder (bit bit_at)
variable {X : Set Completion} {R : Completion → Prop}
variable {ι : Type*} {d : ι → Completion} {s : Completion → ι → Bool}

def Bits (X : Set Completion) (s : Completion → ι → Bool) (d : ι → Completion) :=
  ∀ x ∈ X, ∀ i, d i •ₐ x = bit (s x i)

theorem distinct_bit (h : Bits X s d) {x y : Completion} (j : x ∈ X) (l : y ∈ X)
    (m : s x ≠ s y) : DistinctAt X x y := by
  have w : ∃ i, s x i ≠ s y i := by
    by_contra! e
    exact m (funext e)
  obtain ⟨i,t⟩ := w
  cases e : s x i
  · have q : s y i = true := by cases a : s y i <;> simp_all
    let u := C •ₐ (C ○ (C •ₐ d i)) •ₐ BOT
    have a (b z : Completion) : u •ₐ b •ₐ z = d i •ₐ z •ₐ b •ₐ BOT := by
      unfold u
      rw [tran_apply,comp_apply,tran_apply,tran_apply]
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · intro z v
      rw [a,h z v,bit_at,ite_self]
    · rw [a,h x j,e,bit_at]; rfl
    rw [a,h y l,q,bit_at]; rfl
  have q : s y i = false := by cases a : s y i <;> simp_all
  let u := C •ₐ (C •ₐ d i •ₐ BOT)
  have a (b z : Completion) : u •ₐ b •ₐ z = d i •ₐ z •ₐ BOT •ₐ b := by
    unfold u
    rw [tran_apply,tran_apply]
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro z v
    rw [a,h z v,bit_at,ite_self]
  · rw [a,h x j,e,bit_at]; rfl
  rw [a,h y l,q,bit_at]; rfl

theorem binary_count (h : Checks X R) (t : R TOP) (b : ¬ R BOT) (k : Bits X s d) :
    (s '' X).Countable :=
  count_image h t b s (Set.Subset.refl _) (fun _ j _ l => distinct_bit k j l)

theorem no_bits {d : ℕ → Completion} {s : Completion → ℕ → Bool} (k : Bits X s d)
    (full : ∀ a, ∃ x ∈ X, s x = a) (t : R TOP) (b : ¬ R BOT) : ¬ Checks X R := by
  intro h
  have j := binary_count h t b k
  obtain ⟨u,i⟩ := j.exists_surjective ⟨fun _ => false,full _⟩
  let z := fun n => !((u n).val n)
  obtain ⟨n,v⟩ := i ⟨z,full z⟩
  have e : (u n).val n = !((u n).val n) := congrFun (congrArg Subtype.val v) n
  cases a : (u n).val n <;> simp_all

end Cover

end Hstar.Observation.Completion.Relabel
