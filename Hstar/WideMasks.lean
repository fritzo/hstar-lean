module

public import Hstar.RigidNormalForms
public import Hstar.ConjugationCompleteness
public import Hstar.Mask.Rank
public import Hstar.ProjectionNormalForms
import Hstar.Mask.Density
import Hstar.Pair.Approximation
import Hstar.Semi

/-!
# Increasing the arity of an eta mask's base

The base mask ignores N arguments and calls its input with N BOTs. Its
arrow lift has depth one, independently of N. These finite projections
are used to obtain a structural normalization bound for a masked composite.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def EtaProjection.botMask : Nat → EtaProjection
  | 0 => .identity
  | n + 1 => .arrow .bot (botMask n)

theorem EtaProjection.denote_botMask (n : Nat) :
    (botMask n).denote = (Observation.Behavior.constantMaskPair n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Observation.Behavior.ext
    intro f
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app
        (Observation.Behavior.app (Observation.Behavior.projectionArrow ⊥ (botMask n).denote) f) x = _
    rw [Observation.Behavior.projectionArrow_apply, Observation.Behavior.bot_apply, ih,
      Observation.Behavior.constantMaskPair_section_succ]

namespace Rigid

def ignore {n : Nat} : Nat → Rigid n → Rigid n
  | 0, t => t
  | k + 1, t => .kon (ignore k t)

theorem ignore_applyList {n : Nat} (k : Nat) (t : Rigid n) (xs : List Behavior)
    (h : xs.length = k) (env : Fin n → Behavior) :
    Observation.Behavior.applyList ((ignore k t).denote env) xs = t.denote env := by
  induction k generalizing xs with
  | zero => have he := List.length_eq_zero_iff.mp h; subst xs; rfl
  | succ k ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      change Observation.Behavior.applyList
        (Observation.Behavior.app (Bohm.kon (ignore k t).toBohm |>.denote env) x) xs = _
      rw [Bohm.denote_kon_apply]
      exact ih xs (Nat.succ.inj h)

theorem botMask_ignore {n : Nat} (k : Nat) (t : Rigid n) (env : Fin n → Behavior) :
    Observation.Behavior.app (EtaProjection.botMask k).denote ((ignore k t).denote env) =
      (ignore k t).denote env := by
  apply Observation.Behavior.eq_of_applyList_ofFn k
  intro args
  rw [EtaProjection.denote_botMask, Observation.Behavior.constantMaskPair_section_spine k _ _
    (List.length_ofFn), ignore_applyList k t _ (List.length_replicate),
    ignore_applyList k t _ (List.length_ofFn)]

end Rigid

theorem botMask_eq_ignore {n : Nat} (k : Nat) (f : Behavior) (t : Rigid n)
    (env : Fin n → Behavior)
    (h : t.denote env = Observation.Behavior.applyList f (List.replicate k ⊥)) :
    Observation.Behavior.app (EtaProjection.botMask k).denote f = (Rigid.ignore k t).denote env := by
  apply Observation.Behavior.eq_of_applyList_ofFn k
  intro args
  rw [EtaProjection.denote_botMask, Observation.Behavior.constantMaskPair_section_spine k _ _
    (List.length_ofFn), Rigid.ignore_applyList k t _ (List.length_ofFn)]
  exact h.symm

/-- The masked input variable is rigid: N ignored arguments followed by
the same free variable applied to N BOTs. -/
def Rigid.maskedVariable {n : Nat} (k : Nat) (v : Fin n) : Rigid n :=
  ignore k (.head v (List.replicate k .bot))

theorem Rigid.denote_maskedVariable {n : Nat} (k : Nat) (v : Fin n) (env : Fin n → Behavior) :
    (maskedVariable k v).denote env = Observation.Behavior.app (EtaProjection.botMask k).denote (env v) := by
  apply Eq.symm
  apply botMask_eq_ignore
  rw [Rigid.denote_head]
  simp only [List.map_replicate, Bohm.denote_bot]

def EtaProjection.oneLayerMask (width : Nat) : EtaProjection :=
  .arrow (botMask width) (botMask width)

def oneLayerSectionCore (width : Nat) (sec : Bohm 0) (h : sec.rootBinders ≤ width + 1) : Rigid 1 :=
  sec.runRigidRoot Fin.elim0
    (Rigid.maskedVariable width 0 :: List.replicate width .bot) (by
      simpa only [List.length_cons, List.length_replicate] using h)

theorem denote_oneLayerSectionCore (width : Nat) (sec : Bohm 0)
    (h : sec.rootBinders ≤ width + 1) (env : Fin 1 → Behavior) :
    (oneLayerSectionCore width sec h).denote env =
      Observation.Behavior.applyList
        (Observation.Behavior.app (sec.denote Fin.elim0)
          (Observation.Behavior.app (EtaProjection.botMask width).denote (env 0)))
        (List.replicate width ⊥) := by
  rw [oneLayerSectionCore, Bohm.denote_runRigidRoot_closed]
  simp only [List.map_cons, List.map_replicate, Rigid.denote_maskedVariable]
  simp only [Rigid.denote, Rigid.toBohm, Bohm.denote_bot, Observation.Behavior.applyList]

def oneLayerSection (width : Nat) (sec : Bohm 0) (h : sec.rootBinders ≤ width + 1) : Rigid 1 :=
  Rigid.ignore width (oneLayerSectionCore width sec h)

theorem denote_oneLayerSection (width : Nat) (sec : Bohm 0)
    (h : sec.rootBinders ≤ width + 1) (env : Fin 1 → Behavior) :
    (oneLayerSection width sec h).denote env =
      Observation.Behavior.app
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote (sec.denote Fin.elim0))
        (env 0) := by
  rw [EtaProjection.oneLayerMask, EtaProjection.denote, Observation.Behavior.projectionArrow_apply]
  exact (botMask_eq_ignore width _ _ env (denote_oneLayerSectionCore width sec h env)).symm

/-- A finite normal form for the entire masked composite. The bound concerns
the section's original root binders, not the size of its normalized output. -/
def oneLayerCompositeNormal (width : Nat) (r sec : Bohm 0)
    (h : sec.rootBinders ≤ width + 1) : Bohm 0 :=
  .lam ((EtaProjection.botMask width).normalizer.cut
    (r.runRigid Fin.elim0 [oneLayerSection width sec h]))

theorem denote_oneLayerCompositeNormal (width : Nat) (r sec : Bohm 0)
    (h : sec.rootBinders ≤ width + 1) :
    (oneLayerCompositeNormal width r sec h).denote Fin.elim0 =
      Algebra.comp
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote (r.denote Fin.elim0))
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote (sec.denote Fin.elim0)) := by
  apply Observation.Behavior.ext
  intro x
  rw [oneLayerCompositeNormal, Bohm.denote_lam_apply,
    (EtaProjection.botMask width).normalizer.cut_correct, Bohm.denote_runRigid_closed]
  change Observation.Behavior.app (EtaProjection.botMask width).denote
      (Observation.Behavior.app (r.denote Fin.elim0)
        ((oneLayerSection width sec h).denote (Fin.cases x Fin.elim0))) = _
  rw [Observation.Behavior.comp_apply]
  have hs := denote_oneLayerSection width sec h (Fin.cases x Fin.elim0)
  simp only [Fin.cases_zero] at hs
  rw [← hs, EtaProjection.oneLayerMask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply]
  rw [show oneLayerSection width sec h = Rigid.ignore width (oneLayerSectionCore width sec h) from rfl,
    Rigid.botMask_ignore]

theorem EtaProjection.botMask_top (width : Nat) :
    Observation.Behavior.app (botMask width).denote ⊤ = ⊤ := by
  induction width with
  | zero => exact Observation.Behavior.identity_apply _
  | succ width ih =>
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app
        (Observation.Behavior.app
          (Observation.Behavior.projectionArrow ⊥ (botMask width).denote) ⊤) x =
      Observation.Behavior.app (⊤ : Behavior) x
    rw [Observation.Behavior.projectionArrow_apply, Observation.Behavior.top_apply, ih,
      Observation.Behavior.top_apply]

def EtaProjection.wideMask : Nat → Nat → EtaProjection
  | 0, width => botMask width
  | depth + 1, width => .arrow (wideMask depth width) (wideMask depth width)

theorem EtaProjection.wideMask_rank (depth width : Nat) :
    Observation.Behavior.MaskRank depth (wideMask depth width).denote := by
  induction depth with
  | zero => exact .zero (Observation.Behavior.EtaProjection_le_identity _) (botMask_top width)
  | succ depth ih => exact .arrow ih ih

theorem EtaProjection.wideMask_one (width : Nat) : wideMask 1 width = oneLayerMask width := rfl

namespace Observation.Behavior

/-- The retained depth is chosen before the width, so a normalization
procedure may subsequently choose any width needed by the source syntax. -/
theorem wideMask_pair_context {r sec : Behavior} (c : Context)
    (hsource : c.act (Algebra.pair r sec) ≠ ⊥) :
    ∃ N : Nat, ∀ depth, N ≤ depth → ∀ width,
      c.act (Algebra.pair (app (EtaProjection.wideMask depth width).denote r)
        (app (EtaProjection.wideMask depth width).denote sec)) ≠ ⊥ := by
  obtain ⟨N, hN⟩ := rankedMask_pair_context c hsource
  exact ⟨N, fun depth hd width => hN _ ((EtaProjection.wideMask_rank depth width).antitone hd)⟩

theorem wideMask_pair_admissible {r sec : Behavior} (ha : Algebra.Admissible r sec)
    (depth width : Nat) :
    Algebra.Admissible (app (EtaProjection.wideMask depth width).denote r)
      (app (EtaProjection.wideMask depth width).denote sec) := by
  apply Algebra.admissible_mono ha
  · simpa only [identity_apply] using app_mono
      (EtaProjection_le_identity (EtaProjection.wideMask depth width)) (le_rfl : r ≤ r)
  · simpa only [identity_apply] using app_mono
      (EtaProjection_le_identity (EtaProjection.wideMask depth width)) (le_rfl : sec ≤ sec)

end Observation.Behavior

theorem EtaProjection.oneLayerMask_rank (width : Nat) :
    Observation.Behavior.MaskRank 1 (oneLayerMask width).denote :=
  .arrow (.zero (Observation.Behavior.EtaProjection_le_identity _) (botMask_top width))
    (.zero (Observation.Behavior.EtaProjection_le_identity _) (botMask_top width))

/-- A total syntactic admissibility test for this normalized fragment.
No semantic predicate is used in the implementation. -/
def oneLayerAdmissible (width : Nat) (r sec : Bohm 0) (h : sec.rootBinders ≤ width + 1) : Bool :=
  let result := oneLayerCompositeNormal width r sec h
  identityCompare result.weight result

theorem oneLayerAdmissible_iff (width : Nat) (r sec : Bohm 0) (h : sec.rootBinders ≤ width + 1) :
    oneLayerAdmissible width r sec h = true ↔
      Algebra.Admissible
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote (r.denote Fin.elim0))
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote (sec.denote Fin.elim0)) := by
  rw [oneLayerAdmissible, Observation.Behavior.identityCompare_iff _ _ le_rfl,
    denote_oneLayerCompositeNormal]
  rfl

theorem oneLayerAdmissible_of_admissible (width : Nat) (r sec : Bohm 0)
    (h : sec.rootBinders ≤ width + 1)
    (ha : Algebra.Admissible (r.denote Fin.elim0) (sec.denote Fin.elim0)) :
    oneLayerAdmissible width r sec h = true := by
  apply (oneLayerAdmissible_iff width r sec h).mpr
  apply Algebra.admissible_mono ha
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity
        (EtaProjection.oneLayerMask width)) (le_rfl : r.denote Fin.elim0 ≤ _)
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity
        (EtaProjection.oneLayerMask width)) (le_rfl : sec.denote Fin.elim0 ≤ _)

end Hstar
