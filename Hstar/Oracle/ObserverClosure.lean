module

public import Hstar.Oracle.StageInduction
public import Hstar.Oracle.ObserverBackground
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramInduction

/-! # A single step detects the support of the entire recursive closure -/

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

namespace Observed
variable (h : Observed o) (m : Interprets o s) (i : Indexed.Induction o)
  {f g x y z : A}
local notation "b" => o.const BOT
local notation "d" => o.const D
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y
local infixr:55 " ⊔ₐ " => Indexed.combine o
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
include h

theorem unfold (f x : A) : cl f •ₐ x = x ⊔ₐ f •ₐ (cl f •ₐ x) := by
  rw [h.closure]
  exact (h.fixed _).trans (h.compose ..)

theorem inflation (f x : A) : Below o x (cl f •ₐ x) := by
  rw [h.unfold]
  exact h.left ..

theorem invariant (f x : A) : Below o (f •ₐ (cl f •ₐ x)) (cl f •ₐ x) := by
  have k := h.right x (f •ₐ (cl f •ₐ x))
  rwa [← h.unfold] at k

theorem first (f x : A) : Below o (f •ₐ x) (cl f •ₐ x) :=
  h.trans (h.argument f (h.inflation ..)) (h.invariant ..)

include i

theorem leastClosure (a : Below o x y) (k : Below o (f •ₐ y) y) :
    Below o (cl f •ₐ x) y := by
  rw [h.closure]
  apply h.least i
  rw [h.compose]
  exact h.join_le a k

theorem closure_closed (a : ∀ x, Below o x (f •ₐ x))
    (k : ∀ x, f •ₐ (f •ₐ x) = f •ₐ x) : cl f = f := by
  apply h.ext
  intro x
  apply h.antisymm _ (h.first ..)
  apply h.leastClosure i (a x)
  rw [k]
  exact h.idem _

theorem middle (f x : A) : Below o (cl f •ₐ (f •ₐ x)) (f •ₐ (cl f •ₐ x)) :=
  h.leastClosure i (h.argument _ (h.inflation ..)) (h.argument _ (h.invariant ..))

include m

theorem cap (f x : A) : Below o (cl f •ₐ x) (x ⊔ₐ δ (f •ₐ x)) :=
  h.leastClosure i (h.left ..) (h.trans (h.stable_join m ..) (h.right ..))

theorem one_step (f x : A) :
    Below o (f •ₐ (cl f •ₐ x)) (δ (f •ₐ x)) :=
  h.trans (h.argument f (h.cap m i ..)) (h.stable_join m ..)

theorem interval (a : Below o f g) (k : Below o g (f ∘ₐ cl f)) :
    d ∘ₐ g = d ∘ₐ f := by
  apply h.ext
  intro x
  rw [h.compose,h.compose,m.point,m.point]
  apply h.antisymm _ (h.monoD m (h.ap a x))
  have u := h.ap k x
  rw [h.compose] at u
  have r := h.monoD m (h.trans u (h.one_step m i ..))
  rwa [h.twice m] at r

theorem leftD (f : A) : d ∘ₐ cl f ∘ₐ f = d ∘ₐ f :=
  h.interval m i (h.lift fun x => by rw [h.compose]; exact h.inflation ..)
    (h.lift fun x => by rw [h.compose,h.compose]; exact h.middle i ..)

theorem rightD (f : A) : d ∘ₐ f ∘ₐ cl f = d ∘ₐ f :=
  h.interval m i (h.lift fun x => by rw [h.compose]; exact h.argument f (h.inflation ..))
    (h.idem _)

theorem fixedD (f : A) : μ (d ∘ₐ f) = δ (μ f) := by
  apply h.antisymm
  · rw [← h.fixed_observation m i]
    apply h.least i
    rw [h.compose,m.point]
    have k := h.monoD m (h.stable m f b)
    rwa [h.twice m] at k
  have a := h.monoD m (h.fixed_mono i (h.above m f))
  have k := h.fixed (d ∘ₐ f)
  rw [h.compose,m.point] at k
  exact h.trans a (by rw [k,h.twice m]; exact h.idem _)

theorem before (f : A) : cl (d ∘ₐ f) = o.const I ⊔ₐ (d ∘ₐ f) := by
  apply h.ext
  intro x
  rw [h.distribute,m.point I,m.identity]
  apply h.antisymm _ (h.join_le (h.inflation ..) (h.first ..))
  have a := h.cap m i (d ∘ₐ f) x
  rw [h.compose,m.point,h.twice m] at a
  rw [h.compose,m.point]
  exact a

theorem after (f : A) : d ∘ₐ cl f = d ⊔ₐ d ∘ₐ f := by
  apply h.ext
  intro x
  rw [h.compose,h.distribute,h.compose,m.point,m.point,m.point]
  apply h.antisymm _
    (h.join_le (h.monoD m (h.inflation ..)) (h.monoD m (h.first ..)))
  have a := h.monoD m (h.cap m i f x)
  rwa [h.split m,h.twice m] at a

end Observed
end Hstar.Observation.Completion.Reflection.FirstOrder
