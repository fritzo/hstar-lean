module

public import Hstar.BasicTypes
public import Hstar.ContinuationPairs
import Hstar.Semi

/-!
# The five proposed SEMI probes miss rejection of K

For a retraction r and section s, the probe is λh. r (K (s h)).
K x y = x, I is identity, DIV is the greatest strict function, and
`evalAt x f = f x`. All five probes give at most K; the full SEMI cast
sends K to top. Thus this particular finite menu cannot decide rejection.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def semiKProbe (r s : Behavior) : Behavior :=
  Algebra.comp r (Algebra.comp (Algebra.denote .k) s)

theorem semiKProbe_apply (r s h : Behavior) :
    app (semiKProbe r s) h = app r (app (Algebra.denote .k) (app s h)) := by
  rw [semiKProbe, comp_apply, comp_apply]

theorem semiKProbe_identity :
    semiKProbe (Algebra.denote .identity) (Algebra.denote .identity) = Algebra.denote .k := by
  rw [semiKProbe, Algebra.identity_comp, Algebra.comp_identity]

theorem semiKProbe_strictness : semiKProbe div ⊥ = ⊥ := by
  apply ext
  intro h
  rw [semiKProbe_apply, bot_apply, k_bot, div_bot]

theorem semiKProbe_safety : semiKProbe ⊥ ⊤ = ⊥ := by
  apply ext
  intro h
  rw [semiKProbe_apply, bot_apply, bot_apply]

theorem semiKProbe_single :
    semiKProbe (evalAt ⊤) (Algebra.denote .k) = Algebra.denote .k := by
  apply ext
  intro h
  rw [semiKProbe_apply, evalAt_apply, k_apply]

theorem semiKProbe_double :
    semiKProbe (Algebra.comp (evalAt ⊤) (evalAt ⊤))
      (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) = Algebra.denote .k := by
  apply ext
  intro h
  rw [semiKProbe_apply, comp_apply, evalAt_apply, evalAt_apply, k_apply,
    comp_apply, k_apply]

/-- The exact five pairs in C3.3, with the two evaluation retractions
written as `evalAt TOP` and its square. -/
def reductionSeedProbes : List (Behavior × Behavior) :=
  [(Algebra.denote .identity, Algebra.denote .identity), (div, ⊥), (⊥, ⊤),
    (evalAt ⊤, Algebra.denote .k),
    (Algebra.comp (evalAt ⊤) (evalAt ⊤), Algebra.comp (Algebra.denote .k) (Algebra.denote .k))]

theorem reductionSeedProbes_le_k {p : Behavior × Behavior} (hp : p ∈ reductionSeedProbes) :
    semiKProbe p.1 p.2 ≤ Algebra.denote .k := by
  simp only [reductionSeedProbes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact semiKProbe_identity.le
  · rw [semiKProbe_strictness]; exact _root_.bot_le
  · rw [semiKProbe_safety]; exact _root_.bot_le
  · exact semiKProbe_single.le
  · exact semiKProbe_double.le

theorem k_not_le_identity : ¬ (Algebra.denote .k : Behavior) ≤ Algebra.denote .identity := by
  intro h
  have he := app_mono (app_mono (app_mono h (le_refl (Algebra.denote .identity)))
    (le_refl (⊥ : Behavior))) (le_refl (⊤ : Behavior))
  rw [k_apply, identity_apply, identity_apply, identity_apply, bot_apply] at he
  exact _root_.top_ne_bot (he.antisymm _root_.bot_le)

theorem rawSemi_k : app rawSemi (Algebra.denote .k) = ⊤ := by
  rw [rawSemi_eq_semiCandidate]
  exact semiCandidate_raise k_not_le_identity

theorem reductionSeedProbes_incomplete :
    (∀ p ∈ reductionSeedProbes, semiKProbe p.1 p.2 ≤ Algebra.denote .k) ∧
      app rawSemi (Algebra.denote .k) = ⊤ ∧ (Algebra.denote .k : Behavior) ≠ ⊤ := by
  refine ⟨fun _ hp => reductionSeedProbes_le_k hp, rawSemi_k, ?_⟩
  intro h
  have he := congrArg (fun f => app f ⊥) h
  rw [k_bot, top_apply] at he
  exact bot_ne_top he

end Hstar.Observation.Behavior
