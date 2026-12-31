module

public import Hstar.Oracle.ChurchParametric
public import Hstar.Oracle.ChurchQuote
public import Hstar.Oracle.DependentExport
import Hstar.Oracle.ChurchTreeProgram
import Hstar.Oracle.PolymorphicIdentity

/-! # Every closed Church datum is provably equal to one constructor tree -/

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
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n} {i : Fin n}

theorem ext (h : Restriction.Model o) {x y : A}
    (i : ∀ a : Fin n → A, run o x a = run o y a) : x = y := by
  induction n generalizing x y with
  | zero => exact i Fin.elim0
  | succ n ih =>
    apply h.ext; intro z
    apply ih
    intro a
    have k := i (Fin.cases z a)
    simp only [run,Fin.cases_zero,Fin.cases_succ] at k
    exact k

def treeTerm (t : Church.Tree n) := Translation.closed (quoteTree t)

theorem evaluate (m : Interprets o s) (d : core b ⊆ s)
    (r : A) (a : Fin n → A) (t : Church.Tree n) :
    run o (o.ap (o.const (treeTerm t)) r) a = eval o a t := by
  rw [treeTerm,closed_at m]
  exact quoted t (actions m d) ..

theorem recorded {t : Church.Tree n} (h : Church.Fits sig 0 t) :
    run concrete (concrete.ap (concrete.const (treeTerm t)) marker) (Recording.inputs sig) =
    Recording.record t := by
  have k := Restriction.supports false
  rw [evaluate (certified_interpretation (Restriction.sound false)) k.collection.base,
    Recording.exact h]

theorem distinguish (k : Certified s) {t u : Church.Tree n}
    (l : Church.Fits sig 0 t) (r : Church.Fits sig 0 u)
    (e : Proves s (.eq (treeTerm t) (treeTerm u))) : t = u := by
  apply Recording.injective
  rw [← recorded l,← recorded r,(certified_interpretation k).eq e]

variable (d : Restriction.Base b s)
include d

theorem eq_of_represents {t : Church.Tree n} (i : Represents v t) :
    Proves s (.eq (Translation.closed v) (treeTerm t)) := by
  apply native_eq d
  intro A _ o m
  apply (d.model m).ext; intro r
  apply ext (n := n) (d.model m); intro a
  rw [evaluate m d.collection.base,closed_at m]
  exact i (actions m d.collection.base) ..

theorem normal (i : Derives (typed [] (Church.typeOf sig) v)) :
    ∃ t, Church.Fits sig 0 t ∧ Proves s (.eq (Translation.closed v) (treeTerm t)) := by
  obtain ⟨t,⟨k,h⟩,_⟩ := canonical i
  exact ⟨t,k,eq_of_represents d h⟩

theorem unique (k : Certified s) (i : Derives (typed [] (Church.typeOf sig) v)) :
    ∃! t, Church.Fits sig 0 t ∧ Proves s (.eq (Translation.closed v) (treeTerm t)) := by
  obtain ⟨t,h,e⟩ := normal d i
  refine ⟨t,⟨h,e⟩,?_⟩
  rintro y ⟨j,l⟩
  have m := certified_interpretation k
  apply Recording.injective
  rw [← recorded j,← recorded h,← m.eq l,m.eq e]

omit d in
theorem representation (b : Bool) (i : Derives (typed [] (Church.typeOf sig) v)) :
    ∃! t, Church.Fits sig 0 t ∧ Proves (Restriction.theory b) (.eq (Translation.closed v) (treeTerm t)) :=
  unique (Restriction.supports b) (Restriction.sound b) i

end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
