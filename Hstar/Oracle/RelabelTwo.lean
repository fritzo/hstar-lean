module

public import Hstar.Oracle.RelabelCode
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.RelabelEmbedding

/-! # Two fixed finite probes characterize projections, and one cannot suffice -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

open Reflection
open Formal (first second pointwise)

theorem unpack (s : Commutes F push) (t : Commutes F dispatch) : Natural F := by
  let Q := fun p : Completion => ∀ x : ι → Completion, F (fun i => p •ₐ x i) = p •ₐ F x
  have j : ∀ p q, Q p → Q q → Q (p ○ q) := by
    intro p q a b x
    simp only [comp_apply]
    rw [a (fun i => q •ₐ x i),b x]
  obtain ⟨l,r,c,d⟩ := generate (a := first) (b := second) (c := pointwise first second)
    (d := seed) Q j s t
  exact ⟨l,r,c,d⟩

theorem two {e : ι → Completion} (he : Function.Injective e) :
    Commutes F push ∧ Commutes F dispatch ↔ ∃ i, ∀ x, F x = x i := by
  refine ⟨fun k => (unpack k.1 k.2).projection he,?_⟩
  rintro ⟨i,k⟩
  exact ⟨fun x => by rw [k,k],fun x => by rw [k,k]⟩

/-- Even among unary program operations, no single letter works. -/
theorem no_single (p : Completion) :
    ∃ q : Completion, (∀ x, q •ₐ (p •ₐ x) = p •ₐ (q •ₐ x)) ∧ ∃ x, q •ₐ x ≠ x := by
  by_cases h : ∀ x, p •ₐ x = x
  · refine ⟨BOT,fun x => by rw [h,h],TOP,?_⟩
    rw [bot_apply]
    exact fun j => Behavior.bot_ne_top (embedding.injective j)
  exact ⟨p,fun _ => rfl,not_forall.mp h⟩

theorem not_one [Nonempty ι] (p : Term) :
    ∃ G : (ι → Completion) → Completion, Commutes G p ∧ ¬ (∃ i, ∀ x, G x = x i) := by
  obtain ⟨q,h,x,j⟩ := no_single (value p)
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨fun t => q •ₐ t i,fun t => h (t i),?_⟩
  rintro ⟨k,v⟩
  exact j (v (fun _ => x))

end Hstar.Observation.Completion.Relabel
