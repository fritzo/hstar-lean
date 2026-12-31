module

import Hstar.Oracle.StreamMaps
public import Hstar.Oracle.FourProbes
import Hstar.Oracle.RelabelDiagonal
import Hstar.Oracle.RelabelFocus

/-! # A diagonal experiment rules out a nonprincipal operation on countably many inputs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

open PartrecCompiler (num)
open StreamOrder (num_separated)
namespace Natural
variable (h : Natural F)
include h

theorem index [Countable ι] : ∃ i, ∀ x, F x = x i := by
  obtain ⟨u,inj⟩ := Countable.exists_injective_nat ι
  let label := fun i => embed (num (u i))
  choose p hit miss using fun i => num_separated (u i)
  have diag : F p •ₐ F label = I := by
    rw [← h.ap]
    exact (congrArg F (funext hit)).trans (h.fixes _)
  have live : ∃ i, F p •ₐ label i ≠ BOT := by
    by_contra! z
    have k := h.arbitrary (F p) label
    rw [diag,funext z,show F (fun _ => BOT) = BOT from h.fixes _] at k
    exact Plotkin.idB_ne_bot (embedding.injective k.symm)
  obtain ⟨i,w⟩ := live
  refine ⟨i,h.focus (mask := fun j => p j •ₐ label i) ?_ (hit i) ?_⟩
  · exact fun j n => miss j _ (fun e => n (inj e.symm))
  rw [show (fun j => p j •ₐ label i) = (fun j => p j •ₐ (fun _ : ι => label i) j) from rfl,
    h.ap,show F (fun _ => label i) = label i from h.fixes _]
  exact w

theorem reindex {α : Type*} (u : ι → α) : Natural (fun x => F (fun i => x (u i))) :=
  ⟨fun _ => h.left _,fun _ => h.right _,fun _ => h.apply _,fun _ => h.basis _⟩

end Natural

end Hstar.Observation.Completion.Relabel
