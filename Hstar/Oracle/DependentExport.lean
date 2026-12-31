module

public import Hstar.Oracle.DependentExamples
public import Hstar.Oracle.DependentProgram
public import Hstar.Oracle.FamilyPolyMaximum
import Hstar.Oracle.DependentTransfer
import Hstar.Oracle.ProgramInduction

/-! # From a polymorphic source type to a native order fact -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc

variable {v : DependentSyntax.Expr}

/-- Supply identity for the unused environment of a closed term. -/
def closed (v : DependentSyntax.Expr) := term v ▹ I

theorem closed_at (m : Interprets o s) (v : DependentSyntax.Expr) :
    o.const (closed v) = o.post (term v) (o.const I) := by
  rw [closed,m.ap,m.point]

variable (d : Restriction.Base b s)
include d

theorem endo (h : Derives (typed [] poly v)) :
    Typed s Ty.any Observer.poly (K ▹ closed v) := by
  have k := d.collection.base
  have j := d.collection.wires
  have w : Typed s Ty.any Observer.poly (term v) := read d h
  apply (related_iff k j).mpr
  intro A _ o m e f _
  rw [m.const,m.const,closed_at m,Observer.poly_at d m]
  exact (Observer.poly_at d m ..).mp ((related_iff k j).mp w m _ _ (Ty.universal m k _))

theorem upper (h : Derives (typed [] poly v)) : Proves s (.le (closed v) Observer.maximum) :=
  Observer.export_bound d (endo d h)

theorem identity_upper : Proves s (.le (closed polyId) Observer.maximum) :=
  upper d identity

omit d in
theorem nontrivial (v : DependentSyntax.Expr) :
    ¬ Derives (typed [] (.pi codes fiber) v) :=
  fun h => Observer.no_choice (Restriction.supports false) (Restriction.sound false) (term v)
    (read (Restriction.supports false) h)

end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
