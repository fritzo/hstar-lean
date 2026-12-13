module

import Hstar.Oracle.Learning
import Hstar.Oracle.TreeLaws
public import Hstar.Oracle.ArithmeticFormula
public import Hstar.Oracle.ComputableOrdinal
public import Mathlib.Computability.Partrec

/-! # Uniform limits of finite accessibility certificates -/

@[expose] public noncomputable section

namespace Hstar.QLess

open EffectiveHierarchy Trees

/-- Even allowing arithmetic verification, one system of numerical
certificates for a fixed computable relation has a common rank bound. -/
theorem certificate_bound {e : Nat → Bool} (he : Computable e)
    {accept : Nat → Nat → Prop} (ha : Arithmetical fun _ (p : Nat × Nat) => accept p.1 p.2)
    (sound : ∀ n c, accept n c → Acc (fun i j => e (Nat.pair j i) = true) n) :
    ∃ o, Presented o ∧ ∀ n c (h : accept n c), (sound n c h).rank < o := by
  obtain ⟨edge, hc⟩ := exists_computesChild he
  let f := pairIndex ∘ query edge
  have hf : Primrec f := primrec_query edge
  let S : Set Nat := {k | ∃ n, f n = k ∧ ∃ c, accept n c}
  have sub : S ⊆ Trees.tableIndex := by
    rintro k ⟨n, rfl, c, h⟩
    exact (Trees.tableIndex_pair_iff _ _).mpr ((query_mem_qlessTable_iff hc n).mpr (sound n c h))
  have ar : Arithmetical fun _ (k : Nat) => k ∈ S :=
    ((Arithmetical.ofPrimrecPred (Primrec.eq.comp (hf.comp Primrec.snd) Primrec.fst)).conj
      (ha.ex.comp Primrec.snd)).ex
  obtain ⟨o, ho, cover⟩ := bounded_rows sub (ar.neg.allSequences.congr fun k => by simp)
  refine ⟨o, ho, fun n c h => ?_⟩
  have hm := (rows_pair o (query edge n)).mp (cover ⟨n, rfl, c, h⟩)
  exact ((query_stage_iff hc o n).mp hm).choose_spec

/-- One primitive recursive relation defeats every sound arithmetical
certificate checker. Its roots are fixed before the checker is chosen. -/
theorem incomplete_certificates :
    ∃ e root, Primrec (e : Nat → Bool) ∧ Primrec (root : Nat → Nat) ∧
      ∀ accept : Nat → Nat → Prop,
        (Arithmetical fun _ (p : Nat × Nat) => accept p.1 p.2) →
        (∀ k c, accept k c → Acc (fun i j => e (Nat.pair j i) = true) (root k)) →
        ∃ k, Acc (fun i j => e (Nat.pair j i) = true) (root k) ∧ ∀ c, ¬ accept k c := by
  obtain ⟨e, root, he, hr, eq⟩ := tableIndex_coanalytic.has_computable_accessibility
  refine ⟨e, root, he, hr, fun accept ha hs => ?_⟩
  obtain ⟨k, hk, hn⟩ := misses_row (fun c => {k | accept k c}) ha
    (fun c k h => (eq k).mpr (hs k c h))
  exact ⟨k, (eq k).mp hk, hn⟩

end Hstar.QLess
