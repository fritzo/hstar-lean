module

public import Hstar.KernelRun.Local
public import Hstar.Oracle.WorkConservation

/-! # Conservative installation from finitely many successful program tests -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

open KernelQuote

namespace Law

def plans (c : Law) := c.forward :: (c.inputs.filter c.reverseAt).map c.reverse

def CertifiedBy (c : Law) (l : List Law) :=
  ∀ p ∈ c.plans, Derives (p.context l) p.target

variable {l : List Law} {c : Law}

theorem CertifiedBy.eliminate (h : c.CertifiedBy l) (σ : Nat → Term)
    {xs : List Claim} {y : Claim} (d : Signed.Direction (c.family σ) xs y) :
    Signed.Local (base l) xs y := by
  let t := base l ++ xs.map assume
  have sub : base l ⊆ t := fun _ m => List.mem_append_left _ m
  have use_plan : ∀ p ∈ c.plans, p.sound t := fun p m =>
    Plan.instantiate sub (h p m)
  cases d with
  | forward =>
    refine use_plan c.forward (.head _) σ ?_
    intro r m
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
    exact Signed.given _ (List.mem_map_of_mem j)
  | reverse j k u =>
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp u
    obtain ⟨a,rfl⟩ := p.inverse σ j
    obtain ⟨b,rfl⟩ := c.output.inverse σ k
    have e : p ∈ c.inputs.filter c.reverseAt :=
      List.mem_filter.mpr ⟨m,by simp [reverseAt,a,b]⟩
    refine use_plan (c.reverse p) (.tail _ (List.mem_map_of_mem e)) σ ?_
    intro r n
    rcases List.mem_cons.mp n with rfl|n
    · exact Signed.given _ (.head _)
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp n
    by_cases f : x.eval σ = p.eval σ
    · exact Or.inl f
    exact Or.inr (Signed.given _ (.tail _ (List.mem_filter.mpr
      ⟨List.mem_map_of_mem i,bne_iff_ne.mpr f⟩)))

theorem CertifiedBy.conservative (h : c.CertifiedBy l) :
    Signed.Conservative (base l) [c.family] := by
  apply Signed.iff_local.mpr
  intro r m σ xs y d
  cases List.mem_singleton.mp m
  exact h.eliminate σ d

theorem accelerate {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (h : ∀ p ∈ c.plans, Proves b (p.test l)) :
    Signed.Conservative (base l) [c.family] :=
  CertifiedBy.conservative fun p m => (Plan.checked i j l p).mp (h p m)

theorem safe {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (k : Certified (base l)) (h : ∀ p ∈ c.plans, Proves b (p.test l)) :
    Certified [c.family] :=
  (accelerate i j h).certified k

end Law
end Native

end Hstar.KernelRun
