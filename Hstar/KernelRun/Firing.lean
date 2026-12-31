module

public import Hstar.KernelRun.Laws

/-! # Replay of forward and contrapositive deductions on quoted claims -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

def Has (t : Theory) (p : Claim) := Derives t (evidence p)

variable {t : Theory} {c : Law}

theorem Law.apply (h : c.forward.rule ∈ t) (σ : Nat → Term)
    (i : ∀ p ∈ (c.family σ).inputs, Has t p) : Has t (c.family σ).output := by
  refine Plan.apply (p := c.forward) h σ ?_
  intro r m
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  exact i _ (List.mem_map_of_mem j)

theorem Law.fire (h : c.clauses ⊆ t) (σ : Nat → Term)
    (i : ∀ p ∈ (c.family σ).inputs, Has t p) : Has t (c.family σ).output :=
  Law.apply (c := c) (h (.head _)) σ i

theorem Law.contra (b : exceptions ⊆ t) (h : c.clauses ⊆ t) (σ : Nat → Term)
    {p q u : Claim} (j : Opposite p q) (k : Opposite (c.family σ).output u)
    (m : p ∈ (c.family σ).inputs) (v : Has t u)
    (i : ∀ a ∈ (c.family σ).inputs, a ≠ p → Has t a) : Has t q := by
  obtain ⟨a,r,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,rfl⟩ := a.inverse σ j
  obtain ⟨n,rfl⟩ := c.output.inverse σ k
  have e : a ∈ c.inputs.filter c.reverseAt := List.mem_filter.mpr
    ⟨r,by simp [reverseAt,l,n]⟩
  refine Plan.apply (p := c.reverse a) (h (.tail _ (List.mem_map.mpr ⟨a,e,rfl⟩))) σ ?_
  intro x mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact v
  obtain ⟨z,y,rfl⟩ := List.mem_map.mp mem
  exact discharge b (i (z.eval σ) (List.mem_map_of_mem y))

theorem Law.invoke (h : c.forward.rule ∈ t) (σ : Nat → Term)
    (i : ∀ p ∈ c.inputs, Has t (p.eval σ)) : Has t (c.output.eval σ) := by
  apply Law.apply (c := c) h σ
  intro p m
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  exact i a j

end Native

end Hstar.KernelRun
