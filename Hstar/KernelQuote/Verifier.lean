module

public import Hstar.KernelQuote.Observations
public import Hstar.KernelQuote.Search
import Hstar.KernelQuote.Convergence

/-! # Uniform proof checking includes every malformed candidate -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

def identityTree : Codec QuotedTree := ⟨id,some,fun _ => rfl⟩

variable {α β : Type} (goals : Codec α) (proofs : Codec β) (R : α → β → Prop)

def requests := goals.pair identityTree

def AcceptsTree (x : α × QuotedTree) := ∃ p, proofs.put p = x.2 ∧ R x.1 p

/-- The only assumption about the source checker. Arbitrary proof inputs are in scope. -/
def Effective : Prop := EnumerableOn (requests goals).term (AcceptsTree proofs R)

/-- Supply exactly one pair to the observer, without evaluating either argument. -/
def curry (f : Term) : Term :=
  Expr.closeFin (.const f ⋆ (.const .quotedNode ⋆ v1 ⋆ v0)).bindFin.bindFin

theorem curry_apply (f : Term) (g p : Behavior) :
    val (curry f) ◇ g ◇ p = val f ◇ quotedNode g p := by
  simp only [curry, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

def Verifies (f : Term) :=
  ∀ {s : Bundle}, Head.rules ⊆ s → Certified s → ∀ g w,
    Proves s (.nle (f ▹ goals.term g ▹ Term.quoteTree w) BOT) ↔
      ∃ p, proofs.put p = w ∧ R g p

theorem build_verifier (h : Effective goals proofs R) :
    ∃ f, Verifies goals proofs R f := by
  obtain ⟨f,hf⟩ := compile_observation (requests goals) (AcceptsTree proofs R) h
  refine ⟨curry f,fun i j g w => ?_⟩
  rw [Head.exact i j,app_value,app_value,curry_apply]
  have a := hf i j (g,w)
  rw [Head.exact i j,app_value] at a
  exact a

variable {goals proofs R} {f : Term} (h : Verifies goals proofs R f)
include h

theorem Verifies.check {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (g : α) (p : β) :
    Proves s (.nle (f ▹ goals.term g ▹ proofs.term p) BOT) ↔ R g p := by
  refine (h i j g (proofs.put p)).trans ⟨?_,fun k => ⟨p,rfl,k⟩⟩
  rintro ⟨x,e,k⟩
  rwa [proofs.injective e] at k

theorem Verifies.search {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (g : α) :
    Proves s (.nle (search f ▹ goals.term g) BOT) ↔ ∃ p, R g p := by
  rw [search_iff i j]
  constructor
  · rintro ⟨w,k⟩
    obtain ⟨p,_,e⟩ := (h i j g w).mp k
    exact ⟨p,e⟩
  rintro ⟨p,k⟩
  exact ⟨_,(h.check i j g p).mpr k⟩

end Hstar.KernelQuote
