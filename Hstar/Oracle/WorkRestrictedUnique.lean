module

public import Hstar.Oracle.UniqueFix
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.SamplingProjection
import Hstar.Oracle.SamplingSubstitution

/-! # Disjunction of uniqueness by postcomposition on a restriction
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Fusion
open Samples
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "K" => Completion.embed (Algebra.denote Term.k)
local notation "B" => Completion.embed (Algebra.denote Term.b)
local notation "S" => Completion.embed (Algebra.denote Term.s)
variable {f g r : Completion}

theorem empty (d : Restriction r) : UniqueFix r ↔ ∀ x, ¬ Domain r x := by
  constructor
  · intro i x e
    have h (t) : r ▹ (K ▹ t) = Y ▹ r := i.solve (d.subst.idem _)
    have k := congrArg (fun z => app z x) ((h bot).trans (h top).symm)
    rw [domain_iff.mp e,domain_iff.mp e,k_apply,k_apply] at k
    exact Complement.apart k
  intro i x y a b
  exact a.trans (((d _ _).mpr fun t h => (i t h).elim).trans b)

theorem solve_on (d : Restriction r) (h : ∀ x, Domain r x → UniqueFix (f ▹ x)) :
    UniqueFix (r ◆ S ▹ f) := by
  intro x y a b
  rw [comp_apply] at a b
  refine a.trans (((d _ _).mpr ?_).trans b)
  intro z e
  have l := app_mono a (le_refl z)
  have u := app_mono b (le_refl z)
  rw [domain_iff.mp e,subs_apply] at l u
  rw [subs_apply,subs_apply]
  exact app_mono le_rfl ((h z e) l u)

theorem disjunction (d : Restriction r) :
    UniqueFix (r ◆ B ▹ f) ↔ UniqueFix r ∨ UniqueFix f := by
  constructor
  · intro u
    by_cases n : UniqueFix r
    · exact Or.inl n
    obtain ⟨x,e⟩ := Classical.not_forall.mp (mt (empty d).mpr n)
    have t := Classical.byContradiction e
    have k (z) (b : f ▹ z = z) : (r ◆ B ▹ f) ▹ (r ▹ (K ▹ z)) = r ▹ (K ▹ z) := by
      rw [comp_apply]
      change r ▹ (f ◆ (r ▹ (K ▹ z))) = _
      rw [d.subst.post]
      apply (d.compare ..).mpr
      intro y _
      rw [comp_apply,k_apply,b]
    right
    apply UniqueFix.iff_fixed.mpr
    refine ⟨_,(UniqueFix.unfold _).symm,fun z b => ?_⟩
    have j := congrArg (fun a => a ▹ x) ((u.solve (k z b)).trans
      (u.solve (k _ (UniqueFix.unfold f).symm)).symm)
    rwa [domain_iff.mp t,domain_iff.mp t,k_apply,k_apply] at j
  intro i
  have e : B ▹ f = S ▹ (K ▹ f) := by
    apply ext_app
    intro x
    apply ext_app
    intro y
    change (f ◆ x) ▹ y = _
    rw [comp_apply,subs_apply,k_apply]
  rw [e]
  apply solve_on d
  intro x h
  rw [k_apply]
  exact i.resolve_left (fun u => (empty d).mp u x h)

end Fusion

end Hstar.Observation.Completion.Reflection.Work
