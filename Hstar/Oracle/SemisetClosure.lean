module

public import Hstar.Oracle.Saturation
public import Hstar.Oracle.CompletedClosureLaws

/-! # A completed closure saturating semisets under contextual equality -/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat ClosedLambda
open QLess (qlessTable)
open Completion (embed)

abbrev sem := QLess.meaning qlessTable

/-- Closure under all alternative spellings, without rejecting inequivalent alternatives. -/
def saturate (s : Set Term) : Set Term :=
  {u | ∃ t ∈ s, (Algebra.denote u : Behavior) = Algebra.denote t}

theorem subset_saturate (s : Set Term) : s ⊆ saturate s :=
  fun t ht => ⟨t, ht, rfl⟩

theorem saturate_idem (s : Set Term) : saturate (saturate s) = saturate s := by
  refine Set.Subset.antisymm ?_ (subset_saturate _)
  rintro u ⟨t, ⟨v, hv, he⟩, hu⟩
  exact ⟨v, hv, hu.trans he⟩

theorem sem_app (x y : OTerm) : sem (.app x y) = Completion.app (sem x) (sem y) :=
  (Completion.app_osem (QLess.directed_approx _) _ _).symm

theorem consume_term {x : OTerm} {s : Set Term} (hx : sem x = pack s) (f : OTerm) :
    sem (.app x f) = ⨆ t ∈ s, sem (.app f (.const (quote t))) := by
  simp only [sem_app, hx, consume, show ∀ b, sem (.const b) = embed b from OTerm.osem_const]

theorem consume_name {x : OTerm} {b : Behavior} (hx : sem x = name b) {f : OTerm}
    {z : Completion} (hf : ∀ t, Algebra.denote t = b → sem (.app f (.const (quote t))) = z) :
    sem (.app x f) = z := by
  rw [consume_term hx]
  refine le_antisymm (iSup_le fun t => iSup_le fun ht => (hf t ht).le) ?_
  exact le_iSup_of_le (termOf b) (le_iSup_of_le (denote_termOf b) (hf _ (denote_termOf b)).ge)

/-- Supply the expansion program as the consumer of a semiset. -/
def step : OTerm := .app (.const (Algebra.denote .box)) expand

theorem step_spec {x : OTerm} {s : Set Term} (hx : sem x = pack s) :
    sem (.app step x) = pack (saturate s) := by
  have he : sem (.app step x) = sem (.app x expand) :=
    OTerm.osem_eq_of_forall_interp fun o => box_apply _ _
  rw [he, consume_term hx]
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    exact (expand_name t).le.trans (pack_mono fun u hu => ⟨t, ht, hu⟩)
  · refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨t, ht, he⟩ := hu
    exact le_iSup_of_le t (le_iSup_of_le ht ((member_le
      (show u ∈ {v | (Algebra.denote v : Behavior) = Algebra.denote t} from he)).trans (expand_name t).ge))

/-- Close the step on unrestricted inputs. On semisets one step suffices. -/
def cast : OTerm := OTerm.closureTerm step

theorem cast_isClosure : OTerm.IsClosure (QLess.approx qlessTable) cast :=
  OTerm.osem_eq_of_forall_interp fun o => TypeConstruction.isClosure_closure (OTerm.interp o step)

theorem cast_spec {x : OTerm} {s : Set Term} (hx : sem x = pack s) :
    sem (.app cast x) = pack (saturate s) := by
  have hs := step_spec hx
  have he : sem x ≤ sem (.app step x) := hx.le.trans ((pack_mono (subset_saturate _)).trans hs.ge)
  have hi : sem (.app step (.app step x)) = sem (.app step x) :=
    (step_spec hs).trans ((congrArg pack (saturate_idem _)).trans hs.symm)
  have hd := QLess.directed_approx qlessTable
  refine Eq.trans (le_antisymm ?_ ?_) hs
  · exact (OTerm.osem_app_le hd (le_refl (sem cast)) he).trans (OTerm.osem_V_le hd hi.le)
  · exact (OTerm.osem_app_le hd (le_refl (sem step)) (OTerm.osem_le_closure step x)).trans
      (OTerm.osem_map_closure_le step x)

theorem cast_seed (t : Term) :
    sem (.app cast (.const (box (quote t)))) = name (Algebra.denote t) := by
  rw [cast_spec ((OTerm.osem_const _).trans (pack_singleton t).symm)]
  simp [saturate, name]

theorem cast_fixed_iff {x : OTerm} {s : Set Term} (hx : sem x = pack s) :
    sem (.app cast x) = sem x ↔ saturate s = s := by
  rw [cast_spec hx, hx, le_antisymm_iff, pack_le_iff, pack_le_iff, Set.Subset.antisymm_iff]

end Hstar.Semiset
