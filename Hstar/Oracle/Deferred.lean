module

public import Hstar.Oracle.ForwardLearning

/-! # Discharging outstanding premises in a fair forward derivation -/

@[expose] public section

namespace Hstar.Forward

/-- A conditional finite derivation in the forward engine becomes available
under fair scheduling once each of its outstanding premises has a proof
from the verified inputs alone. No inferred facts are added as axioms. -/
theorem deferred_eventually {α : Type} {rules : Rules α}
    {axioms facts : Nat → Set α} {pending : Finset α} {p : α}
    (run : Fair rules axioms facts)
    (proof : Derives rules ((⋃ n, axioms n) ∪ (pending : Set α)) p)
    (discharge : ∀ q ∈ pending, Derives rules (⋃ n, axioms n) q) :
    ∃ n, p ∈ facts n := by
  apply run.eventually
  apply proof.sound (model := {q | Derives rules (⋃ n, axioms n) q})
  · intro q hq
    exact hq.elim (fun h => .given h) (discharge q)
  · exact fun _ _ r hs => Derives.infer r hs

end Hstar.Forward
