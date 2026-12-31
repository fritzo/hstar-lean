module

public import Hstar.Oracle.RestrictionBasis
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # Substitution and zero-test domains in every interpreted algebra -/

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
local notation "S" => Term.s

namespace Model
variable (a : Collection.Interp o b s) (d : Model o) (e : Four o)
include a d

theorem at_bot : u lo = idA := by
  have m := a.read
  apply d.ext; intro g
  rw [m.point,m.identity]
  apply d.antisymm _ (d.rise ..)
  apply d.lift; intro x
  apply d.restrict
  intro k
  rw [a.obs.bot_app,a.obs.bot_app]
  exact d.bottom _

theorem const (f : A) : u (o.post K f) = o.post .j (o.const D ∘ₐ f) := by
  have m := a.read
  have h := a.obs
  apply d.ext; intro g
  change u (o.post K f) •ₐ g = (o.const D ∘ₐ f) ⊔ₐ g
  apply d.antisymm
  · apply d.lift; intro x
    rw [d.distribute,d.compose,m.point]
    by_cases i : f •ₐ x = lo
    · refine d.trans (d.restrict ?_ _) (d.right ..)
      intro t
      rw [m.konst a.base,i]; exact d.bottom _
    rw [(a.signs _).mpr i]
    exact d.trans (a.greatest _) (d.left ..)
  apply (d.law ..).mpr
  intro x i
  have k := i lo
  rw [m.konst a.base,h.bot_app] at k
  rw [d.distribute,d.compose,m.point,d.bottom_eq k,h.zero,h.bot_join]
  exact d.idem _

omit a in
theorem push (f g : A) :
    Below o (o.post .b g ∘ₐ u f) (u f ∘ₐ o.post .b g) := by
  apply d.lift; intro k
  rw [d.compose,d.compose]
  apply (d.law ..).mpr
  intro x i
  change Below o ((g ∘ₐ (u f •ₐ k)) •ₐ x) ((g ∘ₐ k) •ₐ x)
  rw [d.compose,d.compose,d.apply i]
  exact d.idem _

theorem at_criterion : At o f x ↔ Below o (o.post E x ∘ₐ f) (o.post E x) := by
  have m := a.read
  constructor
  · intro k
    apply d.lift; intro g
    rw [d.compose,m.eval_at a.base,m.eval_at a.base]
    exact k _
  intro i g
  have k := d.ap i g
  rwa [d.compose,m.eval_at a.base,m.eval_at a.base] at k

include e

theorem pointwise (f g k : A) :
    u f •ₐ (o.post S g •ₐ k) = o.post S (u f •ₐ g) •ₐ (u f •ₐ k) := by
  have m := a.read
  have h := a.obs
  apply d.ext; intro x
  rw [Four.eval a e f (o.post S g •ₐ k),m.subs a.base,m.subs a.base,
    Four.eval a e f g,Four.eval a e f k]
  by_cases i : u f •ₐ lo •ₐ x = lo
  · simp only [i,h.zero,h.bot_join]
  have j (y : A) : hi ⊔ₐ y = hi := (d.comm ..).trans (a.greatest _)
  simp only [(a.signs _).mpr i,j,h.top_app]

theorem substitution (f g : A) :
    u f ∘ₐ o.post S g = o.post S (u f •ₐ g) ∘ₐ u f := by
  apply d.ext; intro x
  rw [d.compose,d.compose,d.pointwise a e]

omit e in
theorem reflects (i : At o f x) : o.post E x ∘ₐ u f = o.post E x := by
  apply d.ext; intro g
  rw [d.compose,a.read.eval_at a.base,a.read.eval_at a.base,d.apply i]

end Model
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
