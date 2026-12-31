module

public import Hstar.Oracle.UniverseReflection
public import Hstar.Oracle.AppliedCofinal
import Hstar.Oracle.AppliedAcceleration

/-! # Internal reflection for one membership proof at a time -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Applying
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Work Work.Signed
variable {n : Nat} {p q : Sentence}

/-- Even the theory with no extra universes can talk about proofs
inside any level that happens to exist. -/
theorem reflect_proof (b : Bool) (d : Derivation q p) :
    Proves (theory b) (Key.query (conclusion (reflectsProof q p))) := by
  have a : core b ⊆ theory b := fun _ k => List.mem_append_left _ k
  apply (Key.derive_iff a _).mpr
  apply (Key.interchangeable (List.Subset.refl _) _ _).mpr
  apply FirstOrder.transfer (core_in b premise) (fact_in b premise)
  exact fun o h => (conclusion_iff o _).mpr ⟨h,fun _ m => reflection d m.selection⟩

theorem Stronger.consequence (b : Bool) (q p : Sentence)
    (h : ∀ {A : Type} {e : Rel A} {ok}, SelectionLaws e ok → holds e q → holds e p) :
    Stronger.goal b q p := by
  have r := Presents.supports b (Stronger.induction q)
  have a : assume (Key.query (Stronger.premise q)) ∈ Stronger.theory b q :=
    List.mem_append_right _ (.head _)
  have j := (Key.derive_iff r.core _).mp (.fire a (fun _ => .k) (fun _ k => nomatch k))
  apply (Key.derive_iff r.core _).mpr
  apply derive r.core j
  exact fun o k => (Stronger.conclusion_iff ..).mpr ⟨k,fun _ i => h i.1.selection i.2⟩

/-- One further universe suffices to assert a level satisfying the conclusion. -/
theorem Scales.reflect_proof (b : Bool) (d : Derivation (tower n) p) :
    Proves (Scales.theory b n) (Key.query (Stronger.conclusion (chain (n + 1)) (above p))) := by
  have h := Stronger.consequence b (chain (n + 1)) (above p)
    fun k j => higher d k (chain_tower j)
  simpa using (Scales.interchangeable b n [] _).mpr (by simpa [Stronger.goal] using h :
    Proves (Stronger.theory b (chain (n + 1)) ++ [])
      (Key.query (Stronger.conclusion (chain (n + 1)) (above p))))

/-- The level may be required to contain any given set. -/
theorem Cofinal.reflect_proof (b : Bool) (d : Derivation (tower n) p) :
    Proves (Cofinal.theory b) (Key.query (Stronger.conclusion cofinal (everywhere p))) := by
  have h := Stronger.consequence b cofinal (everywhere p) (cofinal_reflection d)
  simpa using (Cofinal.interchangeable b [] _).mpr (by simpa [Stronger.goal] using h :
    Proves (Stronger.theory b cofinal ++ []) (Key.query (Stronger.conclusion cofinal (everywhere p))))

end Hstar.Observation.Completion.Reflection.FirstOrder.Applying
