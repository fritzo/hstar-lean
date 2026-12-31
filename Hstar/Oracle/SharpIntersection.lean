module

public import Hstar.Oracle.ObserverPullback
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.StreamSearchLimit
import Hstar.Oracle.StreamCountertests

/-! # Individually one comparison, jointly beyond existential verification -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
variable {r : Completion}

open TraceTest StreamOrder Dependent
open Cut.OpenModel (hd hd_pair)

def Accepts (X : Set Completion) (f : Completion) :=
  ∀ x ∈ X, f •ₐ x = I

theorem simple {X : Set Completion} (h : Observes X r) :
    Local (Accepts X) := by
  have i := equal r (K •ₐ (r •ₐ (K •ₐ I)))
  have e : (fun f => r •ₐ f = K •ₐ (r •ₐ (K •ₐ I)) •ₐ f) = Accepts X := by
    funext f
    exact propext (by simp only [k_apply,h.eq,Accepts])
  rwa [e] at i

theorem intersection (u v f : Completion) :
    Accepts (fixed (graph u) ∩ fixed (graph v)) (f ○ hd) ↔
      ∀ x, u •ₐ x = v •ₐ x → f •ₐ x = I := by
  change _ ↔ ∀ x ∈ {x | u •ₐ x = v •ₐ x}, f •ₐ x = I
  rw [← pullback]
  simp only [Set.forall_mem_image,Accepts,comp_apply]

theorem no_intersection :
    ¬ Positive (Accepts (fixed (graph checkLeft) ∩ fixed (graph checkRight))) := by
  intro h
  apply impossible (R := (· = I)) rfl (fun i => Dependent.bot_ne_id i)
  have e : Baire.arrow (· = I) =
      fun f => Accepts (fixed (graph checkLeft) ∩ fixed (graph checkRight))
        (C •ₐ B •ₐ hd •ₐ f) := by
    funext f
    rw [pre]
    exact propext ((rule f).trans (intersection ..).symm)
  rw [e]
  exact h.pre _

/-- Each separate verifier is a single equation on ordinary programs.
There is no existential verifier, even with completed parameters, for the intersection. -/
theorem separation :
    ∃ p q, p ○ p = p ∧ q ○ q = q ∧ p ○ q = p ∧ q ○ p = q ∧
      Local (Accepts (fixed p)) ∧ Local (Accepts (fixed q)) ∧
      ¬ Positive (Accepts (fixed p ∩ fixed q)) :=
  ⟨_,_,absorb ..,absorb ..,absorb ..,absorb ..,
    simple (graph_test _),simple (graph_test _),no_intersection⟩

end Hstar.Observation.Completion.Discovery
