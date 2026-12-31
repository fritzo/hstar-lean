module

public import Hstar.Oracle.AppliedAcceleration
import Hstar.Oracle.ProgramInduction

/-! # A specific program which no stock of set tables can name -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Hstar.Membership Hstar.Membership.Relations
open Indexed (Rule Models box build single)
namespace Applying
open Formal (first second)
variable {A : Type} {n : Nat}
local notation "BOT" => Term.bottom

open Work (Proves)
open Indexed (Named)

def diagonal (o : Ops A) (z : A) := fun x y : Data o z => table o z x x y

theorem omitted {o : Ops A} {z : A} (w : Witness o z) :
    ¬Named (table o z) (diagonal o z) := by
  intro n
  obtain ⟨i,k⟩ := w.universeOf.neg n
  have a := congrFun (congrFun k i) i
  exact iff_not_self (Iff.of_eq a)

def self := Formal.pointwise .identity .identity

theorem excluded {o : Ops A} {z : A} {x : A} (w : Witness o z)
    (h : ∀ y : Data o z, o.ap x y.val = o.ap y.val y.val) : ¬ accepts o z x := by
  intro j
  apply omitted w
  refine ⟨⟨x,j⟩,same fun y u => ?_⟩
  change (o.ap (o.ap x y.val) u.val = _) ↔ _
  rw [h y]
  rfl

def excludedLaw : Form 0 :=
  .all (.imp (conditions laws) (.neg (guard (.var 0) (.lit self))))

theorem excludes {s : Work.Bundle} {o : Ops A} (m : Interprets o s) :
    excludedLaw.true o := by
  intro z
  rw [Form.holds_imp]
  intro k
  apply excluded ((conditions_iff ..).mp k) (x := o.const self)
  intro y
  rw [m.point,self,m.sub,m.identity]

theorem proof (b : Bool) : Proves (Recursion.theory b) (Key.query excludedLaw) := by
  have d := Presents.supports (p := Recursion.premise) b Recursion.induction
  apply (Key.derive_iff d.core _).mpr
  rw [claim_read d.core]
  have := countable
  have k := (Work.reads d.core).logic
  apply k.trans ((claim_read d.core _).mp (Recursion.reads b))
  apply consequence lit k
  intro w u _
  rw [show u = Fin.elim0 by funext i; exact i.elim0]
  exact excludes (interprets d.core d.wiring w)

end Applying
end Hstar.Observation.Completion.Reflection.FirstOrder
