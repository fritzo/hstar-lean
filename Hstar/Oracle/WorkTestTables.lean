module

public import Hstar.Oracle.WorkRetention
import Hstar.Oracle.HyperarithmeticalSupport
public import Hstar.Oracle.KernelPower
import Hstar.Oracle.WorkRuleHard

/-! # No accurate enumeration has uniformly arithmetical zero tables
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Hstar.QLess Hstar.PartrecCompiler Hstar.EffectiveHierarchy
open Kernel

/-- The zero tables of a testing family must recognize every accessibility problem. -/
theorem detects {a : ℕ → Completion} (h : Accurate (Set.range a))
    {e : Behavior} {r : ℕ → ℕ → Prop} (hr : Trees.ComputesChild e r) (n : ℕ) :
    Acc r n ↔ ∀ k, (∀ i, (∀ j, r j i → j ∈ extent (a k)) → i ∈ extent (a k)) →
      n ∈ extent (a k) := by
  constructor
  · exact fun l k b => (accessibility hr n).mpr l _ ((closure_test hr _).mpr b)
  intro b
  apply (treeLaw_iff hr n).mp
  apply h
  intro σ w i
  have j := (closure_test hr _).mp ((premise_at _ _).mp i)
  obtain ⟨k,d⟩ := w 0
  apply (root_at _ _).mpr
  rw [← d] at j ⊢
  exact b k j

theorem no_arithmetic_list (a : ℕ → Completion) (h : Accurate (Set.range a)) :
    ¬ Arithmetical (fun _ (p : ℕ × ℕ) => p.2 ∈ extent (a p.1)) := by
  intro u
  obtain ⟨edge,root,he,hr,ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  obtain ⟨e,k⟩ := Trees.exists_computesChild he.to_comp
  have b : Arithmetical fun _ (p : (ℕ × ℕ) × ℕ) => edge (Nat.pair p.1.2 p.2) = true :=
    Arithmetical.ofPrimrecPred (Primrec.eq.comp
      (he.comp (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const _))
  have j := (b.imp (u.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))).all
  have l := (j.imp u).all
  have m : Arithmetical fun _ i => i ∈ Trees.tableIndex := by
    apply ((l.comp Primrec.snd).imp (u.comp
      (Primrec.pair Primrec.snd (hr.comp Primrec.fst)))).all.congr
    exact fun _ i => ((ha i).trans (detects h k _)).symm
  exact tableIndex_not_hyperarithmetical
    ⟨tableIndex_coanalytic,m.neg.allSequences.congr fun _ => by simp⟩

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
