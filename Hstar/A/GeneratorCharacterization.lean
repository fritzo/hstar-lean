module

public import Hstar.A.Basis
public import Hstar.TypeClosure
import Hstar.A.Reduction
import Hstar.Oracle.CompletedConstants
import Hstar.JoinContinuity

/-!
# Which A generators give closures

The cast is a closure exactly when the width instances cover identity and
composition of each finite prefix of instances adds no observations.
Finite prefixes let an arbitrary outer function inspect several inner
instances in one computation. For a join-preserving cast, pairwise
composition of individual instances suffices.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior Completion Code)
open Observation.Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)

/-- The result of the generator at the exact width-indexed pair. -/
def widthInstance (g : Behavior) (n : Nat) : Behavior := app (widthPair n) g

/-- The join of the instances at widths strictly below the bound. -/
def widthPrefix (g : Behavior) : Nat → Behavior
  | 0 => ⊥
  | n + 1 => widthPrefix g n ⊔ widthInstance g n

theorem widthPrefix_mono (g : Behavior) : Monotone (widthPrefix g) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

theorem widthPrefix_le (g : Behavior) (n : Nat) : widthPrefix g n ≤ app aConstructor g := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact sup_le ih (app_mono (widthPair_le n) le_rfl)

theorem aBind_trace_iff_widthInstance (g : Behavior) (args : List Code) :
    args ∈ (app aConstructor g).traces ↔ ∃ n, args ∈ (widthInstance g n).traces := by
  constructor
  · exact head_trace_of_cover (fun a h => (aConstructor_trace_widthPair a).mp h) g []
  · rintro ⟨n, hn⟩
    exact (traces_le_iff _ _).mpr (app_mono (widthPair_le n) le_rfl) hn

theorem aBind_trace_iff_widthPrefix (g : Behavior) (args : List Code) :
    args ∈ (app aConstructor g).traces ↔ ∃ n, args ∈ (widthPrefix g n).traces := by
  constructor
  · intro ha
    obtain ⟨n, hn⟩ := (aBind_trace_iff_widthInstance g args).mp ha
    exact ⟨n + 1, (traces_le_iff _ _).mpr le_sup_right hn⟩
  · rintro ⟨n, hn⟩
    exact (traces_le_iff _ _).mpr (widthPrefix_le g n) hn

theorem aBind_apply_trace_iff_widthPrefix (g f : Behavior) (args : List Code) :
    args ∈ (app f (app aConstructor g)).traces ↔
      ∃ n, args ∈ (app f (widthPrefix g n)).traces := by
  constructor
  · intro ha
    have hprefix : Completion.embed (app aConstructor g) ≤
        ⨆ n, Completion.embed (widthPrefix g n) := by
      intro a h
      exact (Completion.mem_iSup _ _).mpr ((aBind_trace_iff_widthPrefix g a).mp h)
    have hdir : Directed (· ≤ ·) (widthPrefix g) :=
      fun a b => ⟨max a b, widthPrefix_mono g (le_max_left a b),
        widthPrefix_mono g (le_max_right a b)⟩
    exact (Completion.mem_iSup _ _).mp (Completion.embed_app_le_iSup hdir f hprefix ha)
  · rintro ⟨n, hn⟩
    exact (traces_le_iff _ _).mpr (app_mono le_rfl (widthPrefix_le g n)) hn

theorem aBind_comp_self_trace_iff_widthPrefix (g : Behavior) (args : List Code) :
    args ∈ (Algebra.comp (app aConstructor g) (app aConstructor g)).traces ↔
      ∃ n, args ∈ (Algebra.comp (widthPrefix g n) (widthPrefix g n)).traces := by
  let c := app aConstructor g
  let composeWith := fun u : Behavior => app (Algebra.denote Term.b) u
  have hcompose (u v : Behavior) : app (composeWith u) v = Algebra.comp u v := rfl
  let applyBefore := app (Algebra.denote Term.c) (Algebra.denote Term.b)
  have hbefore (u v : Behavior) : app (app applyBefore v) u = Algebra.comp u v := by
    exact Algebra.c_apply (Algebra.denote Term.b) v u
  constructor
  · intro h
    change args ∈ (Algebra.comp c c).traces at h
    rw [← hcompose] at h
    obtain ⟨n, hn⟩ := (aBind_apply_trace_iff_widthPrefix g (composeWith c) args).mp h
    rw [hcompose, ← hbefore] at hn
    obtain ⟨m, hm⟩ := (aBind_apply_trace_iff_widthPrefix g
      (app applyBefore (widthPrefix g n)) args).mp hn
    rw [hbefore] at hm
    refine ⟨max m n, (traces_le_iff _ _).mpr ?_ hm⟩
    exact Algebra.comp_mono (widthPrefix_mono g (le_max_left m n))
      (widthPrefix_mono g (le_max_right m n))
  · rintro ⟨n, hn⟩
    exact (traces_le_iff _ _).mpr
      (Algebra.comp_mono (widthPrefix_le g n) (widthPrefix_le g n)) hn

/-- An exact criterion involving only traces of identity and width instances.
Each successful observation of a finite composite must be retained by a
single width instance, which may depend on the observation. -/
theorem isClosure_aBind_iff_width_observations (g : Behavior) :
    IsClosure (app aConstructor g) ↔
      (∀ args ∈ (I).traces, ∃ n, args ∈ (widthInstance g n).traces) ∧
      (∀ n args, args ∈ (Algebra.comp (widthPrefix g n) (widthPrefix g n)).traces →
        ∃ m, args ∈ (widthInstance g m).traces) := by
  constructor
  · intro h
    have hidem : Algebra.comp (app aConstructor g) (app aConstructor g) ≤
        app aConstructor g := by
      apply Algebra.le_of_app_le
      intro x
      change app (Algebra.comp (app aConstructor g) (app aConstructor g)) x ≤
        app (app aConstructor g) x
      rw [Behavior.comp_apply, h.idempotent]
    exact ⟨fun _ ha => (aBind_trace_iff_widthInstance g _).mp
      ((traces_le_iff _ _).mpr h.identity_le ha), fun n args ha =>
      (aBind_trace_iff_widthInstance g args).mp
        ((traces_le_iff _ _).mpr hidem ((aBind_comp_self_trace_iff_widthPrefix g args).mpr ⟨n, ha⟩))⟩
  · rintro ⟨he, hi⟩
    have hI : I ≤ app aConstructor g := (traces_le_iff _ _).mp
      fun args ha => (aBind_trace_iff_widthInstance g args).mpr (he args ha)
    have hext (x : Behavior) : x ≤ app (app aConstructor g) x := by
      exact (Algebra.identity_apply x).ge.trans (app_mono hI (le_refl x))
    apply isClosure_of_extensive_idempotent hext
    intro x
    apply le_antisymm _ (hext _)
    rw [← Behavior.comp_apply]
    refine app_mono ((traces_le_iff _ _).mp ?_) le_rfl
    intro args ha
    obtain ⟨n, hn⟩ := (aBind_comp_self_trace_iff_widthPrefix g args).mp ha
    exact (aBind_trace_iff_widthInstance g args).mpr (hi n args hn)

/-- A composite of two admissible instances lies below the composite of
the casts, whether or not either cast preserves joins. -/
theorem aBind_instance_comp_le (g h : Behavior) {r s t u : Behavior}
    (hrs : Algebra.Admissible r s) (htu : Algebra.Admissible t u) :
    Algebra.comp (app (app g r) s) (app (app h t) u) ≤
      Algebra.comp (app aConstructor g) (app aConstructor h) :=
  Algebra.comp_mono (aBind_instance_le g [] hrs) (aBind_instance_le h [] htu)

/-- Composition is covered by pairwise instance composites when the outer
cast preserves binary joins. Individual instances may inspect joins. -/
theorem aBind_comp_le_iff (g h z : Behavior) (hj : PreservesJoin (app aConstructor g)) :
    Algebra.comp (app aConstructor g) (app aConstructor h) ≤ z ↔
      ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
        Algebra.comp (app (app g r) s) (app (app h t) u) ≤ z := by
  constructor
  · exact fun hz _ _ _ _ hrs htu => (aBind_instance_comp_le g h hrs htu).trans hz
  · intro hm
    apply Algebra.le_of_app_le
    intro x
    change app (Algebra.comp (app aConstructor g) (app aConstructor h)) x ≤ app z x
    rw [Behavior.comp_apply]
    have hb (t u : Behavior) (htu : Algebra.Admissible t u) :
        app (app aConstructor g) (app (app (app h t) u) x) ≤ app z x := by
      apply (aConstructor_head_le_iff g [_] _).mpr
      intro r s hrs
      simpa only [applyList, Behavior.comp_apply] using app_mono (hm r s t u hrs htu) (le_refl x)
    apply hj.app_le_of_trace_cover
    · exact ⟨_, hb _ _ Algebra.admissible_identity⟩
    · intro args ha
      obtain ⟨t, u, htu, ht⟩ := (aConstructor_head_trace_iff h [x] args).mp ha
      exact ⟨_, ht, hb t u htu⟩

/-- If the cast preserves binary joins, extensivity and pairwise absorption
are necessary and sufficient. -/
theorem isClosure_aBind_iff_mixed_absorption (g : Behavior)
    (hj : PreservesJoin (app aConstructor g)) :
    IsClosure (app aConstructor g) ↔ I ≤ app aConstructor g ∧
      ∀ r s t u, Algebra.Admissible r s → Algebra.Admissible t u →
        Algebra.comp (app (app g r) s) (app (app g t) u) ≤ app aConstructor g := by
  rw [← aBind_comp_le_iff g g _ hj]
  constructor
  · intro h
    refine ⟨h.identity_le, Algebra.le_of_app_le fun x => ?_⟩
    change app (Algebra.comp (app aConstructor g) (app aConstructor g)) x ≤
      app (app aConstructor g) x
    rw [Behavior.comp_apply, h.idempotent]
  · rintro ⟨he, hm⟩
    have hext (x : Behavior) : x ≤ app (app aConstructor g) x :=
      (Algebra.identity_apply x).ge.trans (app_mono he (le_refl x))
    apply isClosure_of_extensive_idempotent hext
    intro x
    apply le_antisymm _ (hext _)
    rw [← Behavior.comp_apply]
    exact app_mono hm le_rfl

end Hstar.TypeConstruction
