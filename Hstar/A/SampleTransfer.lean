module

public import Mathlib.Data.Finset.Lattice.Fold
import Hstar.JoinDegreeCalculus
import Hstar.Oracle.CompletedConstants
import Mathlib.Order.Filter.AtTopBot.Basic
public import Hstar.A.Eventual
public import Hstar.TypeClosure
import Hstar.A.Transfer

/-! # Closure transfer through finite joins of sampled outputs -/

@[expose] public section

namespace Hstar.Observation.Behavior

open TypeConstruction Filter

local notation "trial" => fun f x b => app (app (samplePair b) f) x

private theorem trial_le (f x : Behavior) (b : Nat) :
    trial f x b ≤ app (app aConstructor f) x :=
  app_mono (app_mono (samplePair_le b) le_rfl) le_rfl

private theorem trial_cover (f x : Behavior) (args : List Code)
    (h : args ∈ (app (app aConstructor f) x).traces) :
    ∃ b, args ∈ (trial f x b).traces := by
  obtain ⟨u, rfl⟩ := ofCode_surjective x
  rw [mem_traces_app] at h
  obtain ⟨b, hb⟩ := (samplePair_eventually_trace f _ h).exists
  exact ⟨b, (mem_traces_app _ _ _).mpr hb⟩

/-- The outer budget and the finite family of inner budgets are independent.
Each individual budget still supplies both fields of one exact pair. -/
theorem isClosure_aBind_iff_finite_joins (f : Behavior)
    (hc : ∀ b, IsClosure (app (samplePair b) f)) :
    IsClosure (app aConstructor f) ↔
      ∀ (x : Behavior) (b : Nat) (s : Finset Nat),
        app (app (samplePair b) f) (s.sup (trial f x)) ≤ app (app aConstructor f) x := by
  constructor
  · intro h x b s
    exact (trial_le f _ b).trans ((app_mono le_rfl (Finset.sup_le (fun i _ => trial_le f x i))).trans_eq
      (h.idempotent x))
  intro h
  have he (x : Behavior) := ((hc 0).extensive x).trans (trial_le f x 0)
  apply isClosure_of_extensive_idempotent he
  intro x
  refine le_antisymm ?_ (he _)
  have hb (b : Nat) := JoinDegree.app_le_of_finite_joins (trial f x) (trial_cover f x) (h x b)
  obtain ⟨b, e⟩ := (samplePair_eventually_apply_le f (app (app aConstructor f) x)
    (app (app aConstructor f) x)).exists
  exact e.mp (hb b)

/-- Each finite batch of outputs at one input can be dominated at arbitrarily
late budgets. The bound may depend on the batch and the input. -/
theorem isClosure_aBind_of_frequent_bounds (f : Behavior)
    (hc : ∀ b, IsClosure (app (samplePair b) f))
    (hd : ∀ x (s : Finset Nat), ∃ᶠ b in atTop, s.sup (trial f x) ≤ trial f x b) :
    IsClosure (app aConstructor f) := by
  apply (isClosure_aBind_iff_finite_joins f hc).mpr
  intro x b s
  refine (trial_le f _ b).trans ?_
  obtain ⟨d, he, hd⟩ := ((samplePair_eventually_apply_le f (s.sup (trial f x))
    (app (app aConstructor f) x)).and_frequently (hd x s)).exists
  exact he.mp ((app_mono le_rfl hd).trans ((hc d).idempotent x |>.trans_le (trial_le f x d)))

/-- In particular, the sampled functions may grow pointwise forever. -/
theorem isClosure_aBind_of_monotone_samples (f : Behavior)
    (hc : ∀ b, IsClosure (app (samplePair b) f))
    (hm : ∀ x, Monotone (trial f x)) :
    IsClosure (app aConstructor f) := by
  apply isClosure_aBind_of_frequent_bounds f hc
  intro x s
  exact ((eventually_ge_atTop (s.sup id)).mono fun b hb =>
    Finset.sup_le fun i hi => hm x ((Finset.le_sup (f := id) hi).trans hb)).frequently

end Hstar.Observation.Behavior
