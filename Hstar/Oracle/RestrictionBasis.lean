module

public import Hstar.Oracle.InternalNames
public import Hstar.Oracle.RestrictionLaw
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # Four algebraic laws imply the quantifier rule for restrictions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Restriction
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "V" => Term.closure
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
local notation "idA" => o.const I
variable {f g h k x y z r t : A}
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local notation "lo" => o.const BOT
local notation "hi" => o.const Term.top
variable {p : A}

def guard (o : Ops A) (x p : A) :=
  product o (o.post .j p) (product o (o.const K) (o.post E x))

structure Four (o : Ops A) : Prop where
  above : ∀ f, Below o (Indexed.combine o (o.const I) f) (o.post U f)
  stable : ∀ f, product o (o.post U f) (o.post U f) = o.post U f
  action : ∀ f g, o.ap (o.post U f) g = Indexed.combine o
    (product o (o.const D) (o.ap (o.post U f) (o.const BOT)))
    (product o g (o.ap (o.post U f) (o.const I)))
  test : ∀ x p, Below o (product o (o.post E x) (o.post U (guard o x p)))
    (Indexed.combine o (o.post E x) (o.post K (o.post D (o.ap p x))))

namespace Four
variable (a : Collection.Interp o b s) (d : Four o)
include a

theorem guard_at (x p g y : A) :
    guard o x p •ₐ g •ₐ y = p •ₐ y ⊔ₐ g •ₐ x := by
  have h := a.obs
  have m := a.read
  rw [guard,h.compose,h.compose,m.eval_at a.base,m.point]
  exact (h.distribute ..).trans (congrArg (Indexed.combine o _) (m.konst a.base _ _))

theorem limit (i : At o f x) (k : Collection.Name o x p) :
    Below o f (guard o x p) := by
  have h := a.obs
  apply h.lift; intro g; apply h.lift; intro y
  rw [guard_at a]
  by_cases j : Below o y x
  · exact h.trans (h.argument _ j) (h.trans (i _) (h.right ..))
  rw [(k _).2.mpr j]
  exact h.trans (a.greatest _) (h.left ..)

include d

theorem eval (f g x : A) : u f •ₐ g •ₐ x =
    o.post D (u f •ₐ lo •ₐ x) ⊔ₐ g •ₐ (u f •ₐ idA •ₐ x) := by
  rw [d.action,a.obs.distribute,a.obs.compose,a.obs.compose,a.read.point]

theorem acts (i : At o f x) (g : A) : Below o (u f •ₐ g •ₐ x) (g •ₐ x) := by
  obtain ⟨p,k⟩ := a.principal x
  have h := a.obs
  have m := a.read
  have j := h.ap (d.test x p) g
  rw [h.compose,h.distribute,m.eval_at a.base,m.eval_at a.base,m.konst a.base,
    (k _).1.mpr (h.idem _),h.zero,h.join_bot] at j
  have v := h.argument (o.const U) (limit a i k)
  rw [m.point,m.point] at v
  exact h.trans (h.ap (h.ap v _) _) j

theorem active (i : u f •ₐ lo •ₐ x = lo) : At o f (u f •ₐ idA •ₐ x) := by
  intro g
  have h := a.obs
  have j := eval a d f (u f •ₐ g) x
  have e := congrArg (fun z => o.ap z g) (d.stable f)
  rw [h.compose] at e
  rw [e,i,h.zero,h.bot_join] at j
  have v := h.trans (h.right ..) (d.above f)
  have l := h.ap (h.ap v g) (u f •ₐ idA •ₐ x)
  rw [← j] at l
  rw [eval a d f g x,i,h.zero,h.bot_join] at l
  exact l

theorem law : Law o := by
  intro f g k
  have h := a.obs
  refine ⟨fun e x i => h.trans (h.ap e _) (acts a d i _),fun e => ?_⟩
  apply h.lift; intro x
  rw [eval a d]
  by_cases i : u f •ₐ lo •ₐ x = lo
  · have j := h.ap (h.ap (h.trans (h.left ..) (d.above f)) idA) x
    rw [a.read.point,a.read.identity,a.read.point,a.read.identity] at j
    exact h.trans (h.argument _ j) (h.trans (e _ (active a d i)) (h.right ..))
  rw [(a.signs _).mpr i]
  exact h.trans (a.greatest _) (h.left ..)

theorem full : Model o := ⟨a.obs.toOrdered,a.obs.ext,law a d⟩

end Four
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
