module

public import Hstar.AritySections
public import Hstar.Eta.Projections
import Hstar.Pair.Approximation

/-!
# Depth of hereditary eta masks

A depth-zero mask is below I and preserves TOP. One arrow layer increases
depth. Composition preserves depth, and every deeper mask is also a
shallower mask. The concrete finite masks start at the one-argument BOT
mask and apply the arrow operation to both sides at each step.

No normalization or A completeness theorem is asserted here.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

inductive MaskRank : Nat → Behavior → Prop where
  | zero {p : Behavior} : p ≤ Algebra.denote .identity → app p ⊤ = ⊤ → MaskRank 0 p
  | arrow {n : Nat} {a b : Behavior} : MaskRank n a → MaskRank n b →
      MaskRank (n + 1) (projectionArrow a b)

theorem MaskRank.le_identity {n : Nat} {p : Behavior} (h : MaskRank n p) :
    p ≤ Algebra.denote .identity := by
  induction h with
  | zero hp _ => exact hp
  | @arrow k a b _ _ ha hb =>
    apply Algebra.le_of_app_le
    intro f
    apply Algebra.le_of_app_le
    intro x
    change app (app (projectionArrow a b) f) x ≤ app (app (Algebra.denote .identity) f) x
    rw [projectionArrow_apply, identity_apply]
    have hb' : app b (app f (app a x)) ≤ app f (app a x) := by
      simpa only [identity_apply] using app_mono hb (le_rfl : app f (app a x) ≤ _)
    exact hb'.trans (app_mono le_rfl (by simpa only [identity_apply] using app_mono ha (le_rfl : x ≤ x)))

theorem MaskRank.top {n : Nat} {p : Behavior} (h : MaskRank n p) : app p ⊤ = ⊤ := by
  induction h with
  | zero _ ht => exact ht
  | arrow _ _ _ hb =>
    apply ext
    intro x
    rw [projectionArrow_apply, top_apply, hb, top_apply]

theorem MaskRank.down {n : Nat} {p : Behavior} (h : MaskRank (n + 1) p) : MaskRank n p := by
  induction n generalizing p with
  | zero => exact .zero h.le_identity h.top
  | succ n ih => cases h with
    | arrow ha hb => exact .arrow (ih ha) (ih hb)

theorem MaskRank.antitone {n m : Nat} {p : Behavior} (h : MaskRank n p) (hm : m ≤ n) : MaskRank m p := by
  induction n with
  | zero => have he : m = 0 := Nat.eq_zero_of_le_zero hm; subst m; exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he | he
    · subst m; exact h
    · exact ih h.down (by omega)

theorem projectionArrow_identity_identity :
    projectionArrow (Algebra.denote .identity) (Algebra.denote .identity) = (Algebra.denote .identity : Behavior) := by
  apply ext
  intro f
  apply ext
  intro x
  rw [projectionArrow_apply, identity_apply, identity_apply, identity_apply]

theorem MaskRank.identity (n : Nat) : MaskRank n (Algebra.denote .identity) := by
  induction n with
  | zero => exact .zero le_rfl (identity_apply _)
  | succ n ih => simpa only [projectionArrow_identity_identity] using MaskRank.arrow ih ih

theorem projectionArrow_comp (a b c d : Behavior) :
    Algebra.comp (projectionArrow a b) (projectionArrow c d) =
      projectionArrow (Algebra.comp c a) (Algebra.comp b d) := by
  apply ext
  intro f
  apply ext
  intro x
  rw [comp_apply, projectionArrow_apply, projectionArrow_apply, projectionArrow_apply,
    comp_apply, comp_apply]

theorem MaskRank.comp {n : Nat} {p q : Behavior} (hp : MaskRank n p) (hq : MaskRank n q) :
    MaskRank n (Algebra.comp p q) := by
  induction n generalizing p q with
  | zero =>
    refine .zero ?_ ?_
    · exact (Algebra.comp_mono hp.le_identity hq.le_identity).trans_eq (Algebra.identity_comp _)
    · rw [comp_apply, hq.top, hp.top]
  | succ n ih =>
    cases hp with | arrow ha hb =>
      cases hq with | arrow hc hd =>
        rw [projectionArrow_comp]
        exact .arrow (ih hc ha) (ih hb hd)

def etaMask : Nat → Behavior
  | 0 => (constantMaskPair 1).2
  | n + 1 => projectionArrow (etaMask n) (etaMask n)

theorem etaMask_rank (n : Nat) : MaskRank n (etaMask n) := by
  induction n with
  | zero =>
    refine .zero ?_ ?_
    · have hadm := Algebra.admissible_mono (constantMaskPair_generated 1).admissible
        (identity_le_constantMaskPair 1) le_rfl
      change (constantMaskPair 1).2 ≤ Algebra.denote .identity
      simpa only [Algebra.Admissible, Algebra.identity_comp] using hadm
    · apply ext
      intro x
      rw [etaMask, constantMaskPair_section_succ, top_apply]
      change app (Algebra.denote .identity) ⊤ = app (⊤ : Behavior) x
      rw [identity_apply, top_apply]
  | succ n ih => exact .arrow ih ih

end Hstar.Observation.Behavior
