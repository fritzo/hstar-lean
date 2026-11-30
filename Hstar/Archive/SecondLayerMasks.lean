module

public import Hstar.Head.NormalForms
import Hstar.Pair.Approximation
import Hstar.Semi

/-!
# Finite normalization through two arrow layers

For a fixed rigid input y, the value p₁ (s y) depends on its next argument
only through that argument's finite BOT spine. A rigid normal form for
this spine therefore gives a rigid normal form for the head application.
Structural normalization follows the original retraction tree. The width
exceeds that tree's weight, so every recursive BOT probe consumes all its
binders and supplies a rigid core. This yields an explicit finite normal
form and an exact Boolean admissibility test for the whole two-layer
masked composite. Arbitrary mask depth is not proved here.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def secondLayerValue {m : Nat} (width : Nat) (sec : Bohm 0) (y : Rigid m) : Bohm m :=
  (EtaProjection.oneLayerMask width).normalizer.cut (sec.runRigid Fin.elim0 [y])

theorem denote_secondLayerValue {m : Nat} (width : Nat) (sec : Bohm 0)
    (y : Rigid m) (target : Fin m → Behavior) :
    (secondLayerValue width sec y).denote target =
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
        (Observation.Behavior.app (sec.denote Fin.elim0) (y.denote target)) := by
  rw [secondLayerValue, (EtaProjection.oneLayerMask width).normalizer.cut_correct,
    Bohm.denote_runRigid_closed]
  rfl

def secondLayerCore {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) : Rigid m :=
  sec.runRigidRoot Fin.elim0
    (y :: Rigid.ignore width core :: List.replicate width .bot) (by
      simpa only [List.length_cons, List.length_replicate] using hs)

def secondLayerResult {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) : Rigid m :=
  Rigid.ignore width (secondLayerCore width sec hs y core)

theorem denote_secondLayerCore {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) (target : Fin m → Behavior) :
    (secondLayerCore width sec hs y core).denote target =
      Observation.Behavior.applyList
        (Observation.Behavior.app
          (Observation.Behavior.app (sec.denote Fin.elim0) (y.denote target))
          ((Rigid.ignore width core).denote target)) (List.replicate width ⊥) := by
  rw [secondLayerCore, Bohm.denote_runRigidRoot_closed]
  simp only [List.map_cons, List.map_replicate, Rigid.denote, Rigid.toBohm,
    Bohm.denote_bot, Observation.Behavior.applyList]

/-- A shared rigid core is chosen before quantifying over the target
environment. Only the finite BOT observation of the supplied argument is
needed; the argument itself need not already have a normal form. -/
theorem secondLayerResult_apply {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y core : Rigid m) (target : Fin m → Behavior)
    (arg : Behavior)
    (ha : core.denote target = Observation.Behavior.applyList arg (List.replicate width ⊥)) :
    (secondLayerResult width sec hs y core).denote target =
      Observation.Behavior.app ((secondLayerValue width sec y).denote target) arg := by
  rw [denote_secondLayerValue, EtaProjection.oneLayerMask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply, botMask_eq_ignore width arg core target ha]
  exact (botMask_eq_ignore width _ _ target
    (denote_secondLayerCore width sec hs y core target)).symm

/-- Keep the generated constant wrappers as ignored binders. Only this
outer lambda is active, independently of the base width. -/
def secondLayerLambdaNormal {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y : Rigid m) : Bohm m :=
  .lam ((secondLayerResult width sec hs (y.rename Fin.succ)
    (.head 0 (List.replicate width .bot))).toBohm)

theorem denote_secondLayerLambdaNormal {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y : Rigid m) (target : Fin m → Behavior) :
    (secondLayerLambdaNormal width sec hs y).denote target =
      (secondLayerValue width sec y).denote target := by
  apply Observation.Behavior.ext
  intro a
  rw [secondLayerLambdaNormal, Bohm.denote_lam_apply]
  have hc : (Rigid.head 0 (List.replicate width (Bohm.bot : Bohm (m + 1)))).denote (Fin.cases a target) =
      Observation.Behavior.applyList a (List.replicate width ⊥) := by
    rw [Rigid.denote_head]
    simp only [Fin.cases_zero, List.map_replicate, Bohm.denote_bot]
  change (secondLayerResult width sec hs (y.rename Fin.succ)
      (.head 0 (List.replicate width .bot))).denote (Fin.cases a target) =
    Observation.Behavior.app ((secondLayerValue width sec y).denote target) a
  rw [secondLayerResult_apply width sec hs (y.rename Fin.succ) _ (Fin.cases a target) a hc,
    denote_secondLayerValue, denote_secondLayerValue, Rigid.denote_rename y Fin.succ (Fin.cases a target)]
  rfl

theorem rigidDepth_secondLayerLambdaNormal {m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y : Rigid m) :
    (secondLayerLambdaNormal width sec hs y).rigidDepth = 1 := by
  simp only [secondLayerLambdaNormal, Bohm.rigidDepth, Rigid.rigidDepth_toBohm]

def secondLayerEnv {n m : Nat} (width : Nat) (sec : Bohm 0) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) : Fin n → Behavior :=
  fun i => match env i with
    | some v => v.denote target
    | none => (secondLayerValue width sec y).denote target

def secondLayerLift {n m : Nat} (env : Fin n → Option (Rigid m)) :
    Fin (n + 1) → Option (Rigid (m + 1)) :=
  Fin.cases (some (.head 0 [])) (fun i => (env i).map (Rigid.rename Fin.succ))

def Bohm.secondLayerNormal {n m : Nat} (t : Bohm n)
    (width : Nat) (sec : Bohm 0) (hs : sec.rootBinders ≤ width + 2)
    (h : t.weight < width) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) (xs : List (Rigid m)) : Bohm m :=
  t.headNormal width h (RigidifyingHead.ofSection sec y hs) env xs

def Bohm.secondLayerRoot {n m : Nat} (t : Bohm n)
    (width : Nat) (sec : Bohm 0) (hs : sec.rootBinders ≤ width + 2)
    (h : t.weight < width) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (hx : t.rootBinders < xs.length) : Rigid m :=
  t.headRoot width h (RigidifyingHead.ofSection sec y hs) env xs hx

def BohmArgs.secondLayerArgs (width : Nat) (sec : Bohm 0) (hs : sec.rootBinders ≤ width + 2)
    {n m : Nat} (args : BohmArgs n) (h : args.weight < width) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) : List (Bohm m) :=
  args.headArgs width h (RigidifyingHead.ofSection sec y hs) env

theorem headEnv_ofSection {n m : Nat} (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (y : Rigid m)
    (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) :
    headEnv (RigidifyingHead.ofSection sec y hs) env target =
      secondLayerEnv width sec y env target := by
  funext i
  cases hi : env i with
  | some v => simp only [headEnv, secondLayerEnv, hi]
  | none =>
    simp only [headEnv, secondLayerEnv, hi]
    rw [RigidifyingHead.denote_ofSection, denote_secondLayerValue]

theorem Bohm.toBohm_secondLayerRoot (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (hx : t.rootBinders < xs.length) :
    (t.secondLayerRoot width sec hs h y env xs hx).toBohm =
      t.secondLayerNormal width sec hs h y env xs :=
  Bohm.toBohm_headRoot width t h (RigidifyingHead.ofSection sec y hs) env xs hx

theorem Bohm.denote_secondLayerNormal (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m))
    (target : Fin m → Behavior) :
    (t.secondLayerNormal width sec hs h y env xs).denote target =
      Observation.Behavior.applyList (t.denote (secondLayerEnv width sec y env target))
        (xs.map (Rigid.denote target)) := by
  rw [Bohm.secondLayerNormal, Bohm.denote_headNormal, headEnv_ofSection]

theorem BohmArgs.denote_secondLayerArgs (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (args : BohmArgs n) (h : args.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (target : Fin m → Behavior) :
    (args.secondLayerArgs width sec hs h y env).map (Bohm.denote target) =
      args.values (secondLayerEnv width sec y env target) := by
  rw [BohmArgs.secondLayerArgs, BohmArgs.denote_headArgs, headEnv_ofSection]

theorem Bohm.rigidDepth_secondLayerNormal (width : Nat) (sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) {n m : Nat} (t : Bohm n) (h : t.weight < width)
    (y : Rigid m) (env : Fin n → Option (Rigid m)) (xs : List (Rigid m)) :
    (t.secondLayerNormal width sec hs h y env xs).rigidDepth ≤ t.rootBinders + 1 :=
  Bohm.rigidDepth_headNormal width t h (RigidifyingHead.ofSection sec y hs) env xs

def Bohm.openInput (r : Bohm 0) : Bohm 1 := (r.rename Fin.elim0).appVar 0

theorem Bohm.denote_openInput (r : Bohm 0) (env : Fin 1 → Behavior) :
    r.openInput.denote env = Observation.Behavior.app (r.denote Fin.elim0) (env 0) := by
  rw [Bohm.openInput, Bohm.denote_appVar, Bohm.denote_rename]
  have he : (fun i : Fin 0 => env (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
  rw [he]

def secondLayerInterposedNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) : Bohm 1 :=
  r.openInput.secondLayerNormal width sec hs hr (.head 0 []) (fun _ => none) []

theorem denote_secondLayerInterposedNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) (target : Fin 1 → Behavior) :
    (secondLayerInterposedNormal width r sec hs hr).denote target =
      Observation.Behavior.app (r.denote Fin.elim0)
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
          (Observation.Behavior.app (sec.denote Fin.elim0) (target 0))) := by
  rw [secondLayerInterposedNormal,
    Bohm.denote_secondLayerNormal width sec hs r.openInput hr (.head 0 []) (fun _ => none) [] target]
  simp only [List.map_nil, Observation.Behavior.applyList]
  rw [Bohm.denote_openInput]
  change Observation.Behavior.app (r.denote Fin.elim0) ((secondLayerValue width sec (.head 0 [])).denote target) = _
  rw [denote_secondLayerValue, Rigid.denote_head]
  rfl

def EtaProjection.twoLayerMask (width : Nat) : EtaProjection :=
  .arrow (oneLayerMask width) (oneLayerMask width)

/-- Width controls the original retraction subtrees as well as the
section's root binders. The returned tree normalizes the whole composite. -/
def secondLayerCompositeNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) : Bohm 0 :=
  .lam ((EtaProjection.oneLayerMask width).normalizer.cut
    ((EtaProjection.oneLayerMask width).normalizer.maskVar 0
      (secondLayerInterposedNormal width r sec hs hr)))

theorem denote_secondLayerCompositeNormal (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) :
    (secondLayerCompositeNormal width r sec hs hr).denote Fin.elim0 =
      Algebra.comp
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (r.denote Fin.elim0))
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (sec.denote Fin.elim0)) := by
  apply Observation.Behavior.ext
  intro x
  rw [secondLayerCompositeNormal, Bohm.denote_lam_apply,
    (EtaProjection.oneLayerMask width).normalizer.cut_correct,
    ProjectionNormalizer.maskVar_correct, denote_secondLayerInterposedNormal]
  simp only [Function.update_self, Fin.cases_zero]
  rw [Observation.Behavior.comp_apply, EtaProjection.twoLayerMask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply, Observation.Behavior.projectionArrow_apply]
  have hi (z : Behavior) :
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote
        (Observation.Behavior.app (EtaProjection.oneLayerMask width).denote z) =
      Observation.Behavior.app (EtaProjection.oneLayerMask width).denote z := by
    simpa only [Observation.Behavior.comp_apply] using
      congrArg (fun f : Behavior => Observation.Behavior.app f z)
        (Observation.Behavior.EtaProjection_idempotent (EtaProjection.oneLayerMask width))
  rw [hi]

theorem EtaProjection.twoLayerMask_rank (width : Nat) :
    Observation.Behavior.MaskRank 2 (twoLayerMask width).denote :=
  .arrow (oneLayerMask_rank width) (oneLayerMask_rank width)

def secondLayerAdmissible (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) : Bool :=
  let result := secondLayerCompositeNormal width r sec hs hr
  identityCompare result.weight result

theorem secondLayerAdmissible_iff (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width) :
    secondLayerAdmissible width r sec hs hr = true ↔
      Algebra.Admissible
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (r.denote Fin.elim0))
        (Observation.Behavior.app (EtaProjection.twoLayerMask width).denote (sec.denote Fin.elim0)) := by
  rw [secondLayerAdmissible, Observation.Behavior.identityCompare_iff _ _ le_rfl,
    denote_secondLayerCompositeNormal]
  rfl

theorem secondLayerAdmissible_of_admissible (width : Nat) (r sec : Bohm 0)
    (hs : sec.rootBinders ≤ width + 2) (hr : r.openInput.weight < width)
    (ha : Algebra.Admissible (r.denote Fin.elim0) (sec.denote Fin.elim0)) :
    secondLayerAdmissible width r sec hs hr = true := by
  apply (secondLayerAdmissible_iff width r sec hs hr).mpr
  apply Algebra.admissible_mono ha
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity
        (EtaProjection.twoLayerMask width)) (le_rfl : r.denote Fin.elim0 ≤ _)
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity
        (EtaProjection.twoLayerMask width)) (le_rfl : sec.denote Fin.elim0 ≤ _)

end Hstar
