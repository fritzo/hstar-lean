module

public import Hstar.Oracle.OrbitObservers
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.WorkFiniteSeparator
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.Profile

/-! # An observer forces a countable cover with uniform response bounds -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)

namespace Cover

variable {X : Set Completion} {r : Completion}

def Tests (X : Set Completion) (p : ℕ → Completion) :=
  (∀ x ∈ X, ∃ i, p i •ₐ annihilator x = BOT) ∧
  ∀ f, (∀ x ∈ X, f •ₐ x = TOP) → ∀ i, p i •ₐ f ≠ BOT

theorem probes (h : TraceTest.Observes X r) : ∃ p, Tests X p := by
  classical
  let b := fun i => embed (Profile.val i)
  let p := fun i => if b i •ₐ (r •ₐ (K •ₐ TOP)) = BOT then K •ₐ TOP else b i ○ r
  have sep : TOP ≠ BOT := fun e => Behavior.bot_ne_top (embedding.injective e.symm)
  refine ⟨p,?_,?_⟩
  · intro x k
    have bad : ¬ r •ₐ (K •ₐ TOP) ≤ r •ₐ annihilator x := by
      intro v
      have z := (h ..).mp v x k
      rw [k_apply,annihilator_apply_of_le le_rfl] at z
      exact sep (le_antisymm z (embed_bot_le _))
    obtain ⟨a,i,j⟩ := Reflection.Work.Signed.Native.finite_separator bad
    obtain ⟨n,u⟩ := Profile.onto a
    exact ⟨n,by simp only [p,b,u,i,ite_eq_right sep,comp_apply,j]⟩
  intro f v i
  have e : r •ₐ f = r •ₐ (K •ₐ TOP) := (h.eq ..).mpr fun x k => by rw [v x k,k_apply]
  unfold p
  split
  · rwa [k_apply]
  next m => rwa [comp_apply,e]

def region (X : Set Completion) (p : Completion) :=
  {x ∈ X | p •ₐ annihilator x = BOT}

theorem uniform {p : ℕ → Completion} (k : Tests X p) (i : ℕ)
    (f : ℕ → Completion) (j : Monotone f) (z : ∀ x ∈ X, (⨆ n, f n) •ₐ x = TOP) :
    ∃ n, ∀ x ∈ region X (p i), f n •ₐ x ≠ BOT := by
  have v : ∃ n, p i •ₐ f n ≠ BOT := by
    by_contra! w
    exact k.2 _ z i (le_antisymm (app_chain _ f j BOT (fun n => (w n).le)) (embed_bot_le _))
  obtain ⟨n,u⟩ := v
  refine ⟨n,?_⟩
  rintro x ⟨_,a⟩ m
  exact u (le_antisymm ((app_mono le_rfl (le_annihilator_iff.mpr m)).trans_eq a)
    (embed_bot_le _))

end Cover

end Hstar.Observation.Completion.Relabel
