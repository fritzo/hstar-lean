module

public import Hstar.LeastFixedPoint
import Hstar.StrictPairCompleteness
public import Hstar.KappaDomain.ObsProbe
public import Hstar.KappaDomain.ObsQuot
import Hstar.KappaDomain.ObsFixed

/-! # An extended observer distinguishes two equal pure behaviors -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable {K : KappaCard.{u}} {M : K.Assignment}

def SkjlTerm.ofPure : Term → SkjlTerm M
  | .s => .s
  | .k => .k
  | .j => .j
  | .app f x => .app (ofPure f) (ofPure x)

local instance (K : KappaCard.{u}) : CombinatoryAlgebra K.ExtDomain where
  app := K.appE
  s := K.combS_E
  k := K.combK_E
  j := K.combJ_E
  app_s := K.appE_combS
  app_k := K.appE_combK

private theorem pure_denote (t : Term) :
    (SkjlTerm.ofPure t : SkjlTerm M).denote = (Algebra.denote t : K.ExtDomain) := by
  induction t with
  | s | k | j => rfl
  | app f x hf hx =>
    rw [SkjlTerm.ofPure, SkjlTerm.denote_app, hf, hx]
    rfl

private theorem pure_Y (K : KappaCard.{u}) :
    (Algebra.denote .leastFixedPoint : K.ExtDomain) = K.combY_E := by
  apply K.extE
  intro f
  let u : K.ExtDomain := Algebra.denote .selfApply
  let d : K.ExtDomain := Algebra.app (Algebra.app (Algebra.denote .b) f) u
  have hu (x) : K.appE u x = K.appE x x :=
    (Algebra.w_apply (Algebra.denote .identity) x).trans
      (congrArg (fun g => Algebra.app g x) (Algebra.identity_apply x))
  have hd (x) : K.appE d x = K.appE f (K.appE x x) :=
    (Algebra.b_apply f u x).trans (congrArg (K.appE f) (hu x))
  have he : K.appE (Algebra.denote .leastFixedPoint) f = K.appE u d := by
    unfold Term.leastFixedPoint
    exact Algebra.closed_abstract_apply _ f
  rw [he, hu]
  exact le_antisymm (diagonal_le hd (K.appE_combY_fix f).le) (K.appE_combY_le (hd d).ge)

namespace Probe

open Observation

/-- Two pure terms, with the same fixed-point program in both interpretations. -/
def pureJoinFix : Term := .app .leastFixedPoint .j

theorem pure_equal :
    (Algebra.denote pureJoinFix : Behavior) = Algebra.denote (.app .k pureJoinFix) := by
  have he : (Algebra.denote pureJoinFix : Behavior) = Top.top :=
    (Behavior.leastFixedPoint_apply (Algebra.denote .j)).trans Behavior.fixed_join_eq_top
  apply Behavior.ext
  intro x
  change Behavior.app (Algebra.denote pureJoinFix) x =
    Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote pureJoinFix)) x
  rw [Behavior.k_apply, he, Behavior.top_apply]

variable (K : KappaCard.{u})

theorem pure_separated :
    ¬ ObsQuot.ofTerm (SkjlTerm.ofPure pureJoinFix : T K) ≤
      ObsQuot.ofTerm (SkjlTerm.ofPure (.app .k pureJoinFix)) := by
  have he : (SkjlTerm.ofPure pureJoinFix : T K).denote = (SkjlTerm.cap : T K).denote := by
    rw [pure_denote, SkjlTerm.denote_cap]
    change K.appE (Algebra.denote .leastFixedPoint) K.combJ_E = _
    rw [pure_Y]
  have hk : (SkjlTerm.ofPure (.app .k pureJoinFix) : T K).denote =
      (SkjlTerm.app .k .cap : T K).denote := by
    rw [SkjlTerm.ofPure, SkjlTerm.denote_app, he]
    rfl
  rw [ObsQuot.sound he, ObsQuot.sound hk]
  exact cap_not_constant K

theorem not_conservative :
    ¬ ∀ t u : Term, (Algebra.denote t : Behavior) ≤ Algebra.denote u →
      ObsQuot.ofTerm (SkjlTerm.ofPure t : T K) ≤ ObsQuot.ofTerm (SkjlTerm.ofPure u) :=
  fun h => pure_separated K (h _ _ pure_equal.le)

end Probe

end Hstar.KappaDomain.KappaCard
