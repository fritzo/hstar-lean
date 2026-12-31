module

public import Hstar.KernelQuote.Verifier
import Hstar.KernelQuote.Convergence
public import Hstar.KernelQuote.Row
import Hstar.KernelQuote.Pack

/-! # The coarsest information order preserving given positive tests -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open Observation (Completion)
open Observation.Completion (embed)
open ExprQuotient (matchTerm)

variable {α β : Type} (labels : Codec β) (R : α → β → Prop)

/-- An input is represented by all the tests on which it succeeds. -/
def profile (x : α) : Completion := row fun t => ∃ y, labels.put y = t ∧ R x y

theorem profile_le (x y : α) :
    profile labels R x ≤ profile labels R y ↔ ∀ t, R x t → R y t := by
  rw [profile,profile,inclusion]
  constructor
  · intro h t k
    obtain ⟨u,e,p⟩ := h _ ⟨t,rfl,k⟩
    rwa [labels.injective e] at p
  rintro h _ ⟨t,rfl,k⟩
  exact ⟨t,rfl,h t k⟩

theorem profile_eq (x y : α) :
    profile labels R x = profile labels R y ↔ ∀ t, R x t ↔ R y t := by
  rw [le_antisymm_iff,profile_le,profile_le]
  exact ⟨fun h t => ⟨h.1 t,h.2 t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

theorem profile_finite (inputs : Codec α) (h : Effective inputs labels R) :
    ∃ f : Term, ∀ x, embed (val (f ▹ inputs.term x)) = profile labels R x := by
  obtain ⟨m,e⟩ := marker (requests inputs) h
  refine ⟨search (keep (curry m)),fun x => collect _ _ _ (fun t => ?_)⟩
  rw [curry_apply]
  exact e (x,t)

theorem profile_test {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    {x : α} {p : Term} (h : embed (val p) = profile labels R x) (t : β) :
    Proves s (.nle (matchTerm (labels.put t) ▹ p) BOT) ↔ R x t := by
  refine (derive_member i j _ h).trans ⟨?_,fun k => ⟨t,rfl,k⟩⟩
  rintro ⟨u,e,k⟩
  rwa [labels.injective e] at k

/-- Tests may all be different programs. Even unproved semantic inequalities constrain them. -/
theorem coarsest {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (q : α → Term) (d : β → Term)
    (h : ∀ x t, Proves s (.nle (d t ▹ q x) BOT) ↔ R x t)
    {x y : α} (e : val (q x) ≤ val (q y)) :
    profile labels R x ≤ profile labels R y := by
  rw [profile_le]
  intro t k
  have a := (h x t).mpr k
  rw [← h, Head.exact i j, app_value]
  rw [Head.exact i j, app_value] at a
  exact fun b => a (le_bot_iff.mp ((app_mono (le_refl (val (d t))) e).trans b.le))

end Hstar.KernelQuote
