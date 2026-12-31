module

public import Hstar.Oracle.ObservationCover
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelOrder

/-! # A single countable cover bounds every terminating experiment -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)

namespace Cover

variable {X : Set Completion} {r : Completion}

/-- One fixed piece works for every experiment. The convergence
hypothesis concerns the whole domain. -/
def BoundedIn (A X : Set Completion) :=
  ∀ f : ℕ → Completion, Monotone f → (∀ x ∈ X, ∃ n, f n •ₐ x ≠ BOT) →
    ∃ n, ∀ x ∈ A, f n •ₐ x ≠ BOT

theorem bounded {p : ℕ → Completion} (k : Tests X p) (i : ℕ) :
    BoundedIn (region X (p i)) X := by
  intro f h t
  let d := embed Behavior.div
  have mono : Monotone (fun n => d ○ f n) := by
    intro n m l
    apply le_of_app_le
    intro x
    rw [comp_apply,comp_apply]
    exact app_mono le_rfl (app_mono (h l) le_rfl)
  have all (x) (hx : x ∈ X) : (⨆ n, d ○ f n) •ₐ x = TOP := by
    obtain ⟨n,j⟩ := t x hx
    refine le_antisymm (le_embed_top _) ?_
    have v := app_mono (le_iSup (fun n => d ○ f n) n) (le_refl x)
    rwa [comp_apply,show d •ₐ (f n •ₐ x) = TOP from Kernel.nonzero j] at v
  obtain ⟨n,j⟩ := uniform k i _ mono all
  refine ⟨n,fun x l e => j x l ?_⟩
  unfold d
  rw [comp_apply,e,app_embed,Behavior.div_bot]

theorem decompose (h : TraceTest.Observes X r) :
    ∃ A : ℕ → Set Completion, (∀ x ∈ X, ∃ i, x ∈ A i) ∧
      ∀ i, A i ⊆ X ∧ BoundedIn (A i) X := by
  obtain ⟨p,k⟩ := probes h
  refine ⟨fun i => region X (p i),fun x j => ?_,fun i => ⟨fun _ l => l.1,bounded k i⟩⟩
  obtain ⟨i,m⟩ := k.1 x j
  exact ⟨i,j,m⟩

end Cover

end Hstar.Observation.Completion.Relabel
