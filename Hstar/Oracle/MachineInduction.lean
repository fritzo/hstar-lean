module

public import Hstar.Oracle.MachineModel
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramActions
public import Hstar.Oracle.StageInduction

/-! # Induction transports simulation squares to full experiment trees -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open TraceTest (machine)
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool} {d e r f g x y : A}
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ○ " => product o
local notation "BOT" => Term.bottom
local notation "μ" => o.post Term.leastFixedPoint
local notation "M" => o.post machine
local notation "pre" => o.post (Term.app Term.c Term.b)
local notation "post" => o.post Term.b

variable (m : Interprets o s) (a : core b ⊆ s) (h : Observed o)
  (i : Indexed.Induction o)
include m a h

theorem forward (k : Below o (post r ○ d) (pre r ○ e)) :
    ∀ f, Below o (iterate o d (f ○ r) ○ pre r) (pre r ○ iterate o e f) := by
  intro f
  apply h.lift
  intro u
  apply h.lift
  intro z
  rw [h.compose,h.compose,before m a,before m a,h.compose,iterate_at m a h,
    iterate_at m a h,h.compose]
  apply h.argument
  apply h.lift
  intro v
  have t := h.ap (h.ap k v) z
  have blue (x y z : A) : post x •ₐ y •ₐ z = x •ₐ (y •ₐ z) := h.compose ..
  rw [h.compose,h.compose,before m a,h.compose,blue] at t
  rw [h.compose,h.compose,h.compose,exchange m a,exchange m a]
  exact h.argument _ t

theorem backward (k : Below o (pre r ○ e) (post r ○ d)) :
    ∀ f, Below o (pre r ○ iterate o e f) (iterate o d (f ○ r) ○ pre r) := by
  intro f
  apply h.lift
  intro u
  apply h.lift
  intro z
  rw [h.compose,h.compose,before m a,before m a,h.compose,iterate_at m a h,
    iterate_at m a h,h.compose]
  apply h.argument
  apply h.lift
  intro v
  have t := h.ap (h.ap k v) z
  have blue (x y z : A) : post x •ₐ y •ₐ z = x •ₐ (y •ₐ z) := h.compose ..
  rw [h.compose,h.compose,before m a,h.compose,blue] at t
  rw [h.compose,h.compose,h.compose,exchange m a,exchange m a]
  exact h.argument _ t

theorem strict (r : A) : Below o (pre r •ₐ o.const BOT) (o.const BOT) := by
  rw [before m a]
  apply h.lift
  intro z
  have t := h.ap (h.bottom (o.post .k (o.const BOT))) (r •ₐ z)
  rw [m.konst a] at t
  rw [h.compose]
  exact h.trans t (h.bottom _)

include i

theorem covariant (k : Below o (post r ○ d) (pre r ○ e)) :
    Below o (M d ○ pre r) (pre r ○ M e) := by
  apply h.lift
  intro f
  rw [h.compose,h.compose,before m a,action m a h,action m a h]
  apply h.least i
  have t := h.ap (forward m a h k f) (μ (iterate o e f))
  rwa [h.compose,h.compose,← h.fixed] at t

theorem contravariant (k : Below o (pre r ○ e) (post r ○ d)) :
    Below o (pre r ○ M e) (M d ○ pre r) := by
  apply h.lift
  intro f
  rw [h.compose,h.compose,before m a r f,action m a h,action m a h]
  exact h.simulate i (pre r) (strict m a h r) (backward m a h k f)

theorem natural (k : post r ○ d = pre r ○ e) :
    M d ○ pre r = pre r ○ M e :=
  h.antisymm (covariant m a h i (by rw [k]; exact h.idem _))
    (contravariant m a h i (by rw [k]; exact h.idem _))

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
