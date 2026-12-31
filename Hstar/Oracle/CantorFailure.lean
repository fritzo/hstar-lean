module

public import Hstar.Oracle.CantorQueries
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.ChoicesCorners
import Hstar.Oracle.BinaryReadings

/-! # There is no countable menu of finite signed queries for the opposite sign -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)

namespace Cantor
open Relabel.Cover
open Streams (stream)
open StreamOrder (bit bit_separated names_stream)
open PartrecCompiler (num)

private theorem read :
    ∃ s : Completion → ℕ → Bool, Bits (Set.range stream) s (fun i => C •ₐ I •ₐ embed (num i)) ∧
      ∀ t, s (stream t) = t := by
  have e : Function.Injective stream := by
    intro t u h
    funext i
    apply bit_separated.injective
    rw [← names_stream t i,h,names_stream]
  have j := Function.leftInverse_invFun e
  refine ⟨Function.invFun stream,?_,j⟩
  rintro _ ⟨t,rfl⟩ i
  rw [tran_apply,identity_apply,names_stream,j t]

theorem not_search : ¬ Search (Set.range stream) (fun f => ¬ live f) := by
  intro h
  obtain ⟨s,i,j⟩ := read
  have k : (Set.univ : Set (ℕ → Bool)).Countable := by
    refine count_reject h ?_ ?_ s (fun t _ => ⟨stream t,⟨t,rfl⟩,j t⟩)
      (fun _ a _ b => distinct_bit i a b)
    · rintro _ ⟨t,rfl⟩ v
      exact v t (silent _ _).2
    intro g u z
    apply z
    exact fun t => (u _ ⟨t,rfl⟩).symm ▸ Choices.extremes.symm
  obtain ⟨f,m⟩ := k.exists_surjective (Set.univ_nonempty)
  let z := fun n => !((f n).val n)
  obtain ⟨n,v⟩ := m ⟨z,Set.mem_univ _⟩
  have e : (f n).val n = !((f n).val n) := congrFun (congrArg Subtype.val v) n
  cases a : (f n).val n <;> simp_all

theorem asymmetry :
    (∃ menu : ℕ → Query, ∀ f, live f ↔ ∃ n, (menu n).holds f) ∧
    ¬ (∃ menu : ℕ → Query, ∀ f, ¬ live f ↔ ∃ n, (menu n).holds f) := by
  refine ⟨⟨depth,exists_depth⟩,?_⟩
  rintro ⟨menu,k⟩
  apply not_search
  simp only [k]
  exact Search.any fun n => (signs _ (menu n)).1

end Cantor

end Hstar.Observation.Completion.Discovery
