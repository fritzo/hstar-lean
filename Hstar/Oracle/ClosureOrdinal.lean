module

public import Hstar.Oracle.Boundedness
import Hstar.Oracle.Learning
import Hstar.Oracle.HyperarithmeticalSupport

/-! # The exact common bound for comparison experiments -/

@[expose] public noncomputable section

namespace Hstar.QLess

open EffectiveHierarchy PartrecCompiler OrdinalApprox

theorem stage_eq_iff_upper (o : Ordinal.{0}) :
    stage o = qlessTable ↔ ∀ i, Presented i → i ≤ o := by
  constructor
  · intro h i hi
    by_contra! lt
    exact stage_ne_table hi (Set.Subset.antisymm (stage_sound i)
      (h ▸ (stage_mono lt.le : stage o ⊆ stage i)))
  · intro h
    apply Set.Subset.antisymm (stage_sound o)
    intro p hp
    obtain ⟨i, hi, hm⟩ := (covered_iff (pairIndex p)).mp
      ((Trees.tableIndex_pair_iff p.1 p.2).mpr hp)
    exact stage_mono (h i hi) ((rows_pair _ _).mp hm)

/-- The ordinal supremum exists in the same universe: choose one
presented bound per true row, a countable family. -/
theorem exists_sup_presented : ∃ o, IsLUB {i | Presented i} o := by
  have cover (p : qlessTable) : ∃ i, Presented i ∧ p.val ∈ stage i := by
    obtain ⟨i, hi, hm⟩ := (covered_iff (pairIndex p.val)).mp
      ((Trees.tableIndex_pair_iff p.val.1 p.val.2).mpr p.property)
    exact ⟨_, hi, (rows_pair _ _).mp hm⟩
  choose f hf hm using cover
  have eq : stage (⨆ p, f p) = qlessTable := by
    apply Set.Subset.antisymm (stage_sound _)
    exact fun p hp => stage_mono (Ordinal.le_iSup f ⟨p, hp⟩) (hm ⟨p, hp⟩)
  exact ⟨_, fun i hi => (stage_eq_iff_upper _).mp eq i hi,
    fun _ hu => Ordinal.iSup_le fun p => hu (hf p)⟩

def cutoff := exists_sup_presented.choose

theorem cutoff_spec : IsLUB {i | Presented i} cutoff :=
  exists_sup_presented.choose_spec

theorem stage_eq_iff (o : Ordinal.{0}) :
    stage o = qlessTable ↔ cutoff ≤ o := by
  rw [stage_eq_iff_upper]
  exact ⟨fun h => cutoff_spec.2 fun i hi => h i hi,
    fun h _ hi => (cutoff_spec.1 hi).trans h⟩

theorem stage_strict {i j : Ordinal.{0}} (hi : i < cutoff) (h : i < j) :
    stage i ⊂ stage j := by
  refine ⟨stage_mono h.le, fun hs => hi.not_ge ((stage_eq_iff _).mp ?_)⟩
  have eq := Set.Subset.antisymm (stage_mono h.le) hs
  have fix : step (stage i) = stage i :=
    lfpApprox_mem_fixedPoints_of_eq step bot_le h le_rfl eq
  exact Set.Subset.antisymm (stage_sound i) (step.lfp_le fix.le)

/-- Even just preserving the zero-input observation of every constantly
true implementation has exactly the full closure ordinal. -/
theorem preserves_true_iff (o : Ordinal.{0}) :
    (∀ t, ComputesPredicate t (fun _ => True) →
      sem (stage o) (.app t (numTerm 0)) = sem qlessTable (.app t (numTerm 0))) ↔
      cutoff ≤ o := by
  rw [← stage_eq_iff]
  exact ⟨fun h => Set.Subset.antisymm (stage_sound o) (contains_of_preserves_true h),
    fun h _ _ => by rw [h]⟩

end Hstar.QLess
