module

public import Hstar.Oracle.ObservationCorners
public import Mathlib.Data.Set.Countable
import Hstar.Oracle.SetComparison
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Exact countability criterion on domains separated by total binary choices -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "BOT" => embed (⊥ : Behavior)

namespace Cover
open TraceTest (Observes)
variable {X : Set Completion} {r : Completion}

theorem few {α : Type*} {A : Set α} (h : Observes X r)
    (f : Completion → α) (onto : A ⊆ f '' X)
    (sep : ∀ x ∈ X, ∀ y ∈ X, f x ≠ f y → Splits X x y ∨ Splits X y x) :
    A.Countable := by
  obtain ⟨p,k⟩ := probes h
  refine Set.Countable.mono (s₂ := ⋃ i, f '' region X (p i)) ?_ ?_
  · intro a ha
    obtain ⟨x,j,rfl⟩ := onto ha
    obtain ⟨i,m⟩ := k.1 x j
    exact Set.mem_iUnion.mpr ⟨i,x,⟨j,m⟩,rfl⟩
  apply Set.countable_iUnion
  intro i
  apply Set.Subsingleton.countable
  rintro _ ⟨x,j,rfl⟩ _ ⟨y,l,rfl⟩
  by_contra e
  exact (sep x j.1 y l.1 e).elim (flat k j l) (flat k l j)

theorem enumerate (h : X.Countable) : ∃ r, Observes X r := by
  rcases X.eq_empty_or_nonempty with e|j
  · refine ⟨BOT,fun f g => ?_⟩
    simp only [e,bot_apply,le_refl,Set.mem_empty_iff_false,false_implies,implies_true]
  obtain ⟨s,k⟩ := h.exists_surjective j
  let t := fun n => C •ₐ I •ₐ (s n).val
  refine ⟨Kernel.pack t,fun f g => ⟨?_,?_⟩⟩
  · intro l x a
    obtain ⟨i,e⟩ := k ⟨x,a⟩
    have z := app_mono l (le_refl (embed (PartrecCompiler.num i)))
    simp only [Kernel.pack_at,t,tran_apply,identity_apply,e] at z
    exact z
  intro l
  simp only [Kernel.pack,iSup_app_left,comp_apply,t,tran_apply,identity_apply]
  exact iSup_mono fun i => app_mono le_rfl (l _ (s i).property)

theorem countable_iff
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Splits X x y ∨ Splits X y x) :
    (∃ r, Observes X r) ↔ X.Countable := by
  refine ⟨?_,enumerate⟩
  rintro ⟨_,h⟩
  exact few h id (fun x a => ⟨x,a,rfl⟩) sep

end Cover

end Hstar.Observation.Completion.Relabel
