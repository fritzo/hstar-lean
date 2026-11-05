module

public import Hstar.NonlinearReconstruction
public import Hstar.HeadExposure
public import Mathlib.Order.GaloisConnection.Defs
import Hstar.AdjointPairs
import Hstar.BohmStrictness
import Hstar.DeflationCore
import Hstar.ExactArityClashes
import Hstar.PairApproximation

/-!
# Joining identity with an unequal-arity head forces the bottom section

The argument expressions of the retraction may depend on its input and
all binders. Only the number of leading binders and head arguments matters.
This includes nonlinear heads, not just first-order coordinate maps.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem raise_iterate_applyList_partial (N : Nat) (x : Behavior) (ys : List Behavior)
    (h : ys.length ≤ N) :
    applyList ((app raise)^[N] x) ys = (app raise)^[N - ys.length] x := by
  have he : (app raise)^[N] x =
      (app raise)^[ys.length] ((app raise)^[N - ys.length] x) := by
    rw [← Function.iterate_add_apply]
    congr 2
    omega
  rw [he]
  exact raise_iterate_applyList ys.length _ ys rfl

theorem no_identity_le_constant_spine (d : Nat) (hd : 0 < d)
    (h : ∀ x : Behavior, x ≤ (app raise)^[d] x) : False := by
  have hh := applyList_mono (h lower) (List.replicate d ⊤)
  rw [raise_iterate_applyList d lower _ (List.length_replicate)] at hh
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [List.replicate_succ, applyList, lower_apply, top_apply, applyList_top] at hh
  have hz := app_mono hh (le_rfl : (⊥ : Behavior) ≤ ⊥)
  rw [top_apply, lower_apply, bot_apply] at hz
  exact not_le_of_gt bot_lt_top hz

theorem no_constant_spine_le_identity (d : Nat) (hd : 0 < d)
    (h : ∀ x : Behavior, (app raise)^[d] x ≤ x) : False := by
  have hh := applyList_mono (h (Algebra.denote .identity)) (List.replicate d ⊥)
  rw [raise_iterate_applyList d _ _ (List.length_replicate)] at hh
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [List.replicate_succ, applyList, identity_apply, applyList_bot] at hh
  have hi : (Algebra.denote .identity : Behavior) ≠ ⊥ := by
    intro hz
    have he := congrArg (fun f : Behavior => app f ⊤) hz
    rw [identity_apply, bot_apply] at he
    exact _root_.top_ne_bot he
  exact hi (hh.antisymm _root_.bot_le)

theorem constant_spine_arity_eq (a b : Nat)
    (h : ∀ x : Behavior, (app raise)^[a] x ≤ (app raise)^[b] x) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    apply no_identity_le_constant_spine (b - a) (by omega)
    intro x
    have hh := applyList_mono (h x) (List.replicate a ⊤)
    rw [raise_iterate_applyList a x _ (List.length_replicate),
      raise_iterate_applyList_partial b x _ (by simp only [List.length_replicate]; omega),
      List.length_replicate] at hh
    exact hh
  · exact hab
  · exfalso
    apply no_constant_spine_le_identity (a - b) (by omega)
    intro x
    have hh := applyList_mono (h x) (List.replicate b ⊤)
    rw [raise_iterate_applyList b x _ (List.length_replicate),
      raise_iterate_applyList_partial a x _ (by simp only [List.length_replicate]; omega),
      List.length_replicate] at hh
    exact hh

def HeadArity (r : Behavior) (binders arguments : Nat) : Prop :=
  ∀ f : Behavior, ∀ xs : List Behavior, xs.length = binders →
    ∃ ys : List Behavior, ys.length = arguments ∧ applyList (app r f) xs = applyList f ys

theorem HeadArity.constant_spine {r : Behavior} {n j : Nat} (h : HeadArity r n j)
    (N : Nat) (hN : j ≤ N) (x : Behavior) :
    app r ((app raise)^[N] x) = (app raise)^[n + (N - j)] x := by
  apply eq_of_applyList_ofFn n
  intro env
  obtain ⟨ys, hy, he⟩ := h ((app raise)^[N] x) (List.ofFn env) (List.length_ofFn)
  rw [he, raise_iterate_applyList_partial N x ys (hy ▸ hN), hy,
    Function.iterate_add_apply, raise_iterate_applyList n _ _ (List.length_ofFn)]

theorem HeadArity.section_eq_bot_of_below_identity {r sec : Behavior} {n j : Nat}
    (h : HeadArity r n j) (hne : n ≠ j) (hadm : Algebra.Admissible r sec)
    (hs : sec ≤ Algebra.denote .identity) : sec = ⊥ := by
  by_contra hn
  obtain ⟨k, hk⟩ := constantFix_of_le_identity hs hn
  let N := k + j
  have hfix : ConstantFix sec N := hk.at_larger N (by omega)
  have he : n + (N - j) = N := by
    apply constant_spine_arity_eq
    intro x
    have hh := (Algebra.admissible_iff r sec).mp hadm ((app raise)^[N] x)
    change app r (app sec ((app raise)^[N] x)) ≤ (app raise)^[N] x at hh
    rw [hfix x, h.constant_spine N (by omega) x] at hh
    exact hh
  exact hne (by omega)

/-- This nonlinear join class is covered as a whole Church pair by the
original DIV/BOT seed. No independent choice of branch witnesses is used. -/
theorem HeadArity.join_identity_le_generated {r sec : Behavior} {n j : Nat}
    (h : HeadArity r n j) (hne : n ≠ j)
    (hadm : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ r) sec) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ r) sec ≤ generatedPairs := by
  have hadms := (Algebra.admissible_sup_left _ _ _).mp hadm
  have hs : sec ≤ Algebra.denote .identity := by
    simpa only [Algebra.Admissible, Algebra.identity_comp] using hadms.1
  have hz := h.section_eq_bot_of_below_identity hne hadms.2 hs
  have hr : (Algebra.denote .identity : Behavior) ⊔ r ≤ div :=
    (le_div_iff_strict _).mpr (admissible_strict hadm)
  exact (pair_mono hr (by rw [hz])).trans strictness_generated.le_generatedPairs

theorem diagonal_headArity : HeadArity diagonal 0 1 := by
  intro f xs hxs
  have hx : xs = [] := List.length_eq_zero_iff.mp hxs
  subst xs
  exact ⟨[f], rfl, diagonal_apply f⟩

theorem admissible_identity_diagonal_section {sec : Behavior}
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ diagonal) sec) : sec = ⊥ := by
  have hs := (Algebra.admissible_sup_left _ _ _).mp h
  exact diagonal_headArity.section_eq_bot_of_below_identity (by decide) hs.2
    (by simpa only [Algebra.Admissible, Algebra.identity_comp] using hs.1)

theorem admissible_identity_diagonal_le_generated {sec : Behavior}
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ diagonal) sec) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ diagonal) sec ≤ generatedPairs :=
  diagonal_headArity.join_identity_le_generated (by decide) h

theorem lower_headArity : HeadArity lower 0 1 := by
  intro f xs hxs
  have hx : xs = [] := List.length_eq_zero_iff.mp hxs
  subst xs
  exact ⟨[⊤], rfl, lower_apply f⟩

theorem le_identity_raise_iff_bot (sec : Behavior) :
    sec ≤ Algebra.denote .identity ∧ sec ≤ raise ↔ sec = ⊥ := by
  constructor
  · intro hs
    exact lower_headArity.section_eq_bot_of_below_identity (by decide)
      ((admissible_galois_right_iff lower_raise_galois sec).mpr hs.2) hs.1
  · intro hz
    rw [hz]
    exact ⟨_root_.bot_le, _root_.bot_le⟩

/-- Even two elementary adjoint retractions need not have a definable
right adjoint after joining. DIV/BOT covers their admissible pair class. -/
theorem identity_lower_no_galois_section :
    ¬ ∃ sec : Behavior, GaloisConnection (app ((Algebra.denote .identity : Behavior) ⊔ lower)) (app sec) := by
  rintro ⟨sec, hg⟩
  have hadm := galois_admissible hg
  have hs := (Algebra.admissible_sup_left _ _ _).mp hadm
  have hz := lower_headArity.section_eq_bot_of_below_identity (by decide) hs.2
    (by simpa only [Algebra.Admissible, Algebra.identity_comp] using hs.1)
  have hu := (hg ⊤ (app ((Algebra.denote .identity : Behavior) ⊔ lower) ⊤)).mp le_rfl
  rw [hz, bot_apply] at hu
  exact not_le_of_gt bot_lt_top hu

end Hstar.Observation.Behavior
