module

public import Hstar.EGraph.Grid

/-!
# Sampling a fixed adversarial application workload

Queries retain only applications in the designated workload. The estimator
may depend on the retained subset. All probabilities are conditional on
the workload selection.
-/

@[expose] public section
noncomputable section
namespace Hstar.EGraph.Grid

open PartrecCompiler Hstar.Diffusion.Quadratic Occupancy Compression

variable {A : Type} (G : Grammar A Unit) (dict : A → Term)
    (estimate : Work → Nat) (names factor : Nat)

def passProbability (w : Work) (depth queries : Nat) :=
  expectStream (evolve G (programs dict) depth) queries fun qs =>
    let s := retained (requests w) qs
    if estimate s ≤ factor * optimal names s then 1 else 0

theorem pass_le {w : Work} (fail : factor * optimal names w < estimate w)
    (depth queries : Nat) :
    passProbability G dict estimate names factor w depth queries ≤
      incomplete G dict w depth queries := by
  apply expectStream_mono
  intro qs _
  by_cases h : retained (requests w) qs = w
  · simp [h, fail.not_ge]
  · dsimp only
    split_ifs <;> simp

variable {G dict} {b : ℝ}

theorem sampled (h : Floor G dict b)
    (encoded : Nat × Nat → Nat) (effective : Computable encoded)
    (agrees : ∀ t n, encoded (encodeTerm t, n) = estimate (workload t n))
    (upper : ∀ w, optimal names w ≤ estimate w) :
    ∃ t, ∀ r : Nat, ∃ cutoff : Nat, ∀ n ≥ cutoff,
      ∃ k : Nat, ∀ depth ≥ k, ∀ ε : ℝ, 0 < ε → ∀ q : Nat,
        Real.log ((workload t n).card / ε) / b ^ k ≤ q →
        passProbability G dict estimate names r (workload t n) depth q ≤ ε := by
  obtain ⟨t, ht⟩ := no_constant_factor names encoded effective (by
    intro t n
    rw [agrees]
    exact upper _)
  refine ⟨t, fun r => ?_⟩
  obtain ⟨cutoff, hc⟩ := ht r
  refine ⟨cutoff, fun n hn => ?_⟩
  have fail := hc n hn
  rw [agrees] at fail
  let size := fun a : Term × Term => choices (.app a.1 a.2)
  refine ⟨(workload t n).sup size, fun depth hd ε he q hq => ?_⟩
  exact (pass_le G dict estimate names r fail depth q).trans
    (h.budget _ hd (fun a ha => Finset.le_sup (f := size) ha) he hq)

end Hstar.EGraph.Grid
