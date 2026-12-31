module

public import Hstar.Oracle.StageInduction
public import Hstar.Oracle.ObserverBackground
import Hstar.Oracle.ProgramInduction

/-! # Consequences of the strict observation bound without case splits -/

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

theorem lift (a : ∀ x, Below o (f •ₐ x) (g •ₐ x)) : Below o f g := by
  apply h.ext
  intro x
  rw [h.distribute]
  exact a x

theorem bot_join (x : A) : b ⊔ₐ x = x := h.bottom x

theorem join_bot (x : A) : x ⊔ₐ b = x := (h.comm ..).trans (h.bottom x)

theorem increase (f x y : A) :
    Below o (f •ₐ (x ⊔ₐ y)) ((f •ₐ x) ⊔ₐ δ y) := by
  have a := h.bound (f ∘ₐ o.post .j x) y
  rw [h.compose,h.compose] at a
  change Below o (f •ₐ (x ⊔ₐ y)) ((f •ₐ (x ⊔ₐ b)) ⊔ₐ δ y) at a
  rwa [h.join_bot] at a

theorem strict_bound (k : f •ₐ b = b) (x : A) : Below o (f •ₐ x) (δ x) := by
  have a := h.bound f x
  rwa [k,h.bot_join] at a

include m

theorem up (x : A) : Below o x (δ x) := by
  have a := h.bound (o.const I) x
  rwa [m.point,m.point,m.identity,m.identity,h.bot_join] at a

theorem max_strict (k : f •ₐ b = b) : Below o f d :=
  h.lift fun x => by rw [m.point]; exact h.strict_bound k x

theorem monoD (k : Below o x y) : Below o (δ x) (δ y) := by
  rw [m.post,m.post]
  exact h.argument _ k

theorem twice (x : A) : δ (δ x) = δ x := by
  apply h.antisymm _ (h.up m _)
  have a := h.bound (d ∘ₐ d) x
  simp only [h.compose,m.point,h.zero,h.bot_join] at a
  exact a

theorem split (x y : A) : δ (x ⊔ₐ y) = δ x ⊔ₐ δ y := by
  apply h.antisymm _ (h.join_le (h.monoD m (h.left ..)) (h.monoD m (h.right ..)))
  rw [m.post D (x ⊔ₐ y),m.post D x]
  exact h.increase ..

theorem above (f : A) : Below o f (d ∘ₐ f) := by
  apply h.lift
  intro x
  rw [h.compose,m.point]
  exact h.up m _

theorem repeatD (f : A) : d ∘ₐ d ∘ₐ f = d ∘ₐ f := by
  apply h.ext
  intro x
  rw [h.compose,h.compose,m.point,m.point D (f •ₐ x),h.twice m]

theorem stable (f x : A) : Below o (f •ₐ δ (f •ₐ x)) (δ (f •ₐ x)) := by
  have k := h.bound f (δ (f •ₐ x))
  rw [h.twice m] at k
  exact h.trans k (h.join_le (h.trans (h.argument f (h.bottom x)) (h.up m _)) (h.idem _))

theorem stable_join (f x : A) :
    Below o (f •ₐ (x ⊔ₐ δ (f •ₐ x))) (δ (f •ₐ x)) := by
  have a := h.increase f x (δ (f •ₐ x))
  rw [h.twice m] at a
  exact h.trans a (h.join_le (h.up m _) (h.idem _))

include i

theorem fixed_observation (f : A) : δ (f •ₐ b) = δ (μ f) := by
  apply h.antisymm
  · have a := h.monoD m (h.argument f (h.bottom (μ f)))
    rwa [← h.fixed] at a
  have k := h.monoD m (h.least i (h.stable m f b))
  rwa [h.twice m] at k

end Observed
end Hstar.Observation.Completion.Reflection.FirstOrder
