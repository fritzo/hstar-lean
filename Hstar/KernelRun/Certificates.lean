module

public import Hstar.KernelRun.Fast
public import Hstar.KernelRun.Accelerate

/-! # Practical checking of a finite proof per orientation -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

open KernelQuote

/-- A proof certificate is a stream of rule numbers and simultaneous assignments. -/
def trace (steps : List (Nat × List QuotedTree)) : QuotedTree :=
  steps.foldr (fun (i,l) w => push i (l.foldr .node .leaf) w) .leaf

def Plan.valid (l : List Law) (p : Plan) (w : QuotedTree) :=
  verify (p.context l) [p.target] w

theorem Plan.valid_iff {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (l : List Law) (p : Plan) (w : QuotedTree) :
    p.valid l w = true ↔ Proves b (.nle
      ((checker (p.context l)).check ▹ Term.quoteTree p.target ▹ Term.quoteTree w) .bottom) :=
  (Horn.checked ..).trans ((checker _).verify i j p.target w).symm

def validate (l : List Law) : List Plan → List QuotedTree → Bool
  | [], [] => true
  | p :: ps, w :: ws => p.valid l w && validate l ps ws
  | _, _ => false

theorem validate_iff (l : List Law) (ps : List Plan) :
    (∃ ws, validate l ps ws = true) ↔
    ∀ p ∈ ps, Derives (p.context l) p.target := by
  induction ps with
  | nil => exact iff_of_true ⟨[],rfl⟩ (fun _ h => nomatch h)
  | cons p ps ih =>
    constructor
    · rintro ⟨_ | ⟨w,ws⟩,h⟩
      · contradiction
      rw [validate,Bool.and_eq_true] at h
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact (complete ..).mp ⟨w,(Horn.checked ..).mp h.1⟩
      exact ih.mp ⟨ws,h.2⟩ q m
    intro h
    obtain ⟨w,u⟩ := (complete ..).mpr (h p (.head _))
    obtain ⟨ws,v⟩ := ih.mpr fun q m => h q (.tail _ m)
    exact ⟨w :: ws,Bool.and_eq_true _ _ |>.mpr ⟨(Horn.checked ..).mpr u,v⟩⟩

theorem admit_rule {l : List Law} {c : Law} {ws : List QuotedTree}
    (h : validate l c.plans ws = true) : Signed.Conservative (base l) [c.family] :=
  Law.CertifiedBy.conservative ((validate_iff l c.plans).mp ⟨ws,h⟩)

/-- The exact same check can be delegated to the nine rules. -/
theorem program_iff {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (l : List Law) (c : Law) :
    (∃ ws, validate l c.plans ws = true) ↔ ∀ p ∈ c.plans, Proves b (p.test l) := by
  rw [validate_iff]
  simp only [Plan.checked i j]

end Native

end Hstar.KernelRun
