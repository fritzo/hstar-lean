module

public import Hstar.ArityJoin
import Hstar.AdjointPairs
import Hstar.BohmStrictness
import Hstar.HeadReadback
import Hstar.NormalReadback
import Hstar.PairApproximation
import Hstar.PermutationReconstruction

/-!
# Balanced heads have a common generated nonbottom section

The canonical pair rounds n arguments to TOP on its retraction side and
BOT on its section side. It belongs to the original family. Its retraction
dominates every head with n binders and n head arguments, however nonlinear
those arguments are. Together with ArityJoin this decides existence of a
nonbottom section for I joined with a single such head, by arity alone.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def constantMaskPair : Nat → PairData
  | 0 => (Algebra.denote .identity, Algebra.denote .identity)
  | n + 1 => arrowPair (⊥, ⊤) (constantMaskPair n)

theorem constantMaskPair_generated (n : Nat) : GeneratedPair (constantMaskPair n) := by
  induction n with
  | zero => exact identity_pair_generated
  | succ n ih => exact safety_generated.arrow ih

theorem constantMaskPair_retract_succ (n : Nat) (f x : Behavior) :
    app (app (constantMaskPair (n + 1)).1 f) x = app (constantMaskPair n).1 (app f ⊤) := by
  rw [constantMaskPair, arrowPair_retraction, comp_apply, comp_apply, top_apply]

theorem constantMaskPair_section_succ (n : Nat) (f x : Behavior) :
    app (app (constantMaskPair (n + 1)).2 f) x = app (constantMaskPair n).2 (app f ⊥) := by
  rw [constantMaskPair, arrowPair_section, comp_apply, comp_apply, bot_apply]

theorem constantMaskPair_retract_spine (n : Nat) (f : Behavior) (xs : List Behavior)
    (hx : xs.length = n) :
    applyList (app (constantMaskPair n).1 f) xs = applyList f (List.replicate n ⊤) := by
  induction n generalizing f xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp hx
    subst xs
    exact identity_apply f
  | succ n ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      rw [applyList, constantMaskPair_retract_succ, ih _ xs (Nat.succ.inj hx), List.replicate_succ]
      rfl

theorem constantMaskPair_section_spine (n : Nat) (f : Behavior) (xs : List Behavior)
    (hx : xs.length = n) :
    applyList (app (constantMaskPair n).2 f) xs = applyList f (List.replicate n ⊥) := by
  induction n generalizing f xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp hx
    subst xs
    exact identity_apply f
  | succ n ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      rw [applyList, constantMaskPair_section_succ, ih _ xs (Nat.succ.inj hx), List.replicate_succ]
      rfl

theorem constantMaskPair_section_ne_bot (n : Nat) : (constantMaskPair n).2 ≠ ⊥ := by
  intro hz
  have hh := constantMaskPair_section_spine n (⊤ : Behavior) (List.replicate n ⊤) (List.length_replicate)
  rw [hz, bot_apply, applyList_bot, applyList_top] at hh
  exact bot_ne_top hh

theorem identity_le_constantMaskPair (n : Nat) : Algebra.denote (.identity : Term) ≤ (constantMaskPair n).1 := by
  apply Algebra.le_of_app_le
  intro f
  change app (Algebra.denote .identity) f ≤ app (constantMaskPair n).1 f
  rw [identity_apply]
  apply le_of_applyList_fin n
  intro env
  rw [constantMaskPair_retract_spine n f _ (by simp only [List.length_reverse, List.length_ofFn])]
  apply applyList_mono₂ le_rfl
  have hs : ∀ xs : List Behavior, List.Forall₂ (· ≤ ·) xs (List.replicate xs.length ⊤) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons _root_.le_top ih
  simpa only [List.length_reverse, List.length_ofFn] using hs (List.ofFn env).reverse

theorem HeadArity.le_constantMaskPair {r : Behavior} {n : Nat} (h : HeadArity r n n) :
    r ≤ (constantMaskPair n).1 := by
  apply Algebra.le_of_app_le
  intro f
  change app r f ≤ app (constantMaskPair n).1 f
  apply le_of_applyList_fin n
  intro env
  obtain ⟨ys, hy, he⟩ := h f (List.ofFn env).reverse (by simp only [List.length_reverse, List.length_ofFn])
  rw [he, constantMaskPair_retract_spine n f _ (by simp only [List.length_reverse, List.length_ofFn])]
  have hs : ∀ xs : List Behavior, List.Forall₂ (· ≤ ·) xs (List.replicate xs.length ⊤) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons _root_.le_top ih
  exact applyList_mono₂ le_rfl (by simpa only [hy] using hs ys)

/-- One original generated pair dominates both I and this arbitrary
balanced nonlinear head, and supplies a nonbottom section. -/
theorem HeadArity.balanced_generated_section {r : Behavior} {n : Nat} (h : HeadArity r n n) :
    ∃ p : PairData, GeneratedPair p ∧ (Algebra.denote .identity : Behavior) ⊔ r ≤ p.1 ∧ p.2 ≠ ⊥ :=
  ⟨constantMaskPair n, constantMaskPair_generated n,
    sup_le (identity_le_constantMaskPair n) h.le_constantMaskPair, constantMaskPair_section_ne_bot n⟩

theorem HeadArity.nonbottom_join_section_iff {r : Behavior} {n j : Nat} (h : HeadArity r n j) :
    (∃ sec : Behavior, sec ≠ ⊥ ∧ Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ r) sec) ↔ n = j := by
  constructor
  · rintro ⟨sec, hsec, hadm⟩
    by_contra hne
    have hs := (Algebra.admissible_sup_left _ _ _).mp hadm
    exact hsec (h.section_eq_bot_of_below_identity hne hs.2
      (by simpa only [Algebra.Admissible, Algebra.identity_comp] using hs.1))
  · intro heq
    subst j
    obtain ⟨p, hp, hbound, hn⟩ := h.balanced_generated_section
    exact ⟨p.2, hn, Algebra.admissible_mono hp.admissible hbound le_rfl⟩

end Hstar.Observation.Behavior
