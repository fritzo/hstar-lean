module

public import Hstar.Oracle.StageInduction
public import Hstar.Oracle.ObserverBackground
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ObserverClosure
public import Hstar.Oracle.WorkSupportGround
import Hstar.Oracle.ObserverCompiler
import Hstar.Oracle.ProgramInduction

/-! # The third mask is constant even without a two-valued detector -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "Y" => Term.leastFixedPoint
local notation "V" => Term.closure
local notation "D" => Term.div
local notation "I" => Term.identity
local notation "J" => Indexed.combine
variable {A : Type} {o : Ops A} {s : Bundle}

open Work.Signed
local notation "L" => Saturate.l
local notation "R" => Saturate.r
local notation "M" => Fusion.maskTerm
local notation "T" => Support.detector
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local infixr:55 " ⊔ₐ " => Indexed.combine o
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local notation "d" => o.const D
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y

namespace Observed
variable (h : Observed o) (m : Interprets o s) (i : Indexed.Induction o)
include h
local notation "t" => o.const TOP
local notation "l" => o.const BOT

theorem bot_app (x : A) : l •ₐ x = l := by
  have a := h.constant l x
  rwa [h.zero] at a

theorem top_app (x : A) : t •ₐ x = t := by
  have a := h.constant (o.const I) x
  rwa [h.top] at a

include m

theorem greatest (x : A) : Below o x t := by
  have k := h.ap (h.up m (o.const I)) x
  rwa [m.point I,m.identity,h.top,h.top_app] at k

theorem detect_join (f : A) : d ∘ₐ o.post .j f = d ⊔ₐ δ f := by
  apply h.ext
  intro x
  rw [h.compose,h.distribute,m.point D,m.point D]
  change δ (f ⊔ₐ x) = δ x ⊔ₐ δ f •ₐ x
  rw [h.split m,h.comm,h.constant]

theorem detect_support (f : A) : δ (d ∘ₐ f) = δ f := by
  apply h.antisymm _ (h.monoD m (h.above m f))
  have j : (d ∘ₐ l) = l := by
    apply h.ext
    intro x
    rw [h.compose,h.bot_app,m.point D,h.zero]
  have a := h.bound (d ∘ₐ o.const T) f
  simp only [h.compose,m.point T,m.detect,m.point D,j,h.zero,h.bot_join] at a
  exact a

theorem mask_detect (f : A) : d ∘ₐ o.post M f = d ∘ₐ o.post .j f := by
  rw [m.mask,h.detect_join m,h.detect_join m,h.detect_support m]

theorem square (f : A) : o.post M (o.post M f) = o.post .j d ⊔ₐ δ f := by
  rw [m.mask,h.mask_detect m,h.detect_join m]
  apply h.ext
  intro x
  rw [h.distribute,h.constant]
  change (d ⊔ₐ δ f) ⊔ₐ x = (d ⊔ₐ x) ⊔ₐ δ f
  rw [h.assoc,h.assoc,h.comm (δ f) x]

theorem cube (f : A) : o.post M (o.post M (o.post M f)) = t := by
  have k : Below o (o.const I) (o.post M f) := by
    apply h.lift
    intro x
    rw [m.point I,m.identity,m.mask]
    exact h.right ..
  have a := h.monoD m k
  rw [h.top] at a
  rw [h.square m]
  exact h.antisymm (h.greatest m _) (h.trans a (h.right ..))

theorem fixedMask : μ (o.const M) = t := by
  have k := h.fixed (o.const M)
  rw [m.point M] at k
  conv => lhs; rw [k,k,k]
  exact h.cube m _

include i

theorem mask_least (f : A) : μ (o.post M f) = d ∘ₐ f := by
  rw [m.mask]
  apply h.antisymm
  · exact h.least i (h.join_le (h.idem _) (h.idem _))
  rw [h.fixed]
  exact h.left ..

theorem closedT : cl (o.const T) = o.const T := by
  apply h.closure_closed i
  · intro x
    rw [m.point,m.detect]
    exact h.above m _
  intro x
  simp only [m.point T,m.detect,h.repeatD m]

end Observed
end Hstar.Observation.Completion.Reflection.FirstOrder
