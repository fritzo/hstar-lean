module

public import Hstar.KernelQuote.Profiles
public import Hstar.KernelQuote.Residual
import Hstar.Oracle.CompletedLimits

/-! # A context acts on the representation by ordinary application -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))

open Observation (Completion)
open Observation.Completion (embed)

variable {α β : Type} (letters : Codec β) (R : α → List β → Prop)

theorem list_head (a : β) (w : List β) :
    letters.list.put (a :: w) = QuotedTree.node (letters.put a) (letters.list.put w) := rfl

/-- Supplying BOT and a letter test consumes one constructor around the hole. -/
theorem derivative {a : β} {x y : α} (h : ∀ w, R x (a :: w) ↔ R y w) :
    after (letters.put a) (profile letters.list R x) = profile letters.list R y := by
  rw [profile,after_row,profile,same]
  intro t
  constructor
  · rintro ⟨w,e,k⟩
    rcases w with _ | ⟨b,w⟩
    · contradiction
    rw [list_head] at e
    obtain ⟨e,l⟩ := QuotedTree.node.inj e
    cases letters.injective e
    exact ⟨w,l,(h w).mp k⟩
  rintro ⟨w,rfl,k⟩
  exact ⟨a :: w,rfl,(h w).mpr k⟩

theorem advance_profile {a : β} {x y : α} {p : Term}
    (h : ∀ w, R x (a :: w) ↔ R y w) (e : embed (val p) = profile letters.list R x) :
    embed (val (advance (letters.put a) p)) = profile letters.list R y := by
  rw [advance_value,e,derivative letters R h]

theorem derivative_mono (a : QuotedTree) {x y : Completion} (h : x ≤ y) :
    after a x ≤ after a y := by
  unfold after
  exact Observation.Completion.app_mono (Observation.Completion.app_mono h le_rfl) le_rfl

end Hstar.KernelQuote
