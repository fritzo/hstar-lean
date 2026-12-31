module

public import Hstar.Oracle.VariableInterpretation
import Hstar.Oracle.VariableSoundness
public import Hstar.Oracle.DependentExport
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramInduction

/-! # Literal program equality from polymorphism and information order -/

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

open Work.Signed
local notation "lo" => o.const Term.bottom
local notation "hi" => o.const Term.top
local notation "Self" => o.const Observer.universeKey

def singleton (o : Ops A) (z : A) : Catalog o where
  fiber r x y := x = y ∧ (r ≠ o.const Observer.universeKey → x = z)
  partialEq _ :=
    ⟨fun i => ⟨i.1.symm,fun k => i.1.symm.trans (i.2 k)⟩,
      fun i j => ⟨i.1.trans j.1,i.2⟩⟩
  self _ _ := ⟨And.left,fun i => ⟨i,fun n => (n rfl).elim⟩⟩

variable (d : Restriction.Base b s) (m : Interprets o s)
include d m

theorem extremes : lo ≠ Self ∧ hi ≠ Self := by
  have j := d.collection.interpret m
  have a := d.model m
  constructor
  · intro e
    have k := congrArg (fun z => (z •ₐ hi) •ₐ lo) e
    change lo •ₐ hi •ₐ lo = Self •ₐ hi •ₐ lo at k
    rw [Observer.idempotent d m,a.compose,j.obs.bot_app,j.obs.bot_app,j.obs.top_app] at k
    exact j.distinct k
  intro e
  have k := congrArg (fun z => (z •ₐ lo) •ₐ lo) e
  change hi •ₐ lo •ₐ lo = Self •ₐ lo •ₐ lo at k
  rw [Observer.idempotent d m,a.compose,j.obs.top_app,j.obs.top_app,j.obs.bot_app] at k
  exact j.distinct k.symm

theorem marked (h : Derives (typed [] poly v)) (e x r : A) (k : r ≠ Self) :
    o.post (term v) e •ₐ r •ₐ x = x := by
  let q := singleton o x
  have i : q.Equal [] poly v v := Catalog.sound (actions m d.collection.base) q h
  have p := i e e trivial
  have l := d.collection.base
  simp only [poly,Catalog.atType,q.codes_at (actions m d.collection.base),fiber,term,m.couple_first l,m.couple_second l,m.dot] at p
  have c : q.fiber r x x := ⟨rfl,fun _ => rfl⟩
  exact (p r r rfl x x c).2 k

theorem point (h : Derives (typed [] poly v)) (e r x : A) :
    o.post (term v) e •ₐ r •ₐ x = x := by
  have a := d.model m
  have z := d.collection.interpret m
  have i := a.ap (a.argument (o.post (term v) e) (a.bottom r)) x
  have j := a.ap (a.argument (o.post (term v) e) (z.greatest r)) x
  rw [marked d m h _ _ _ (extremes d m).1] at i
  rw [marked d m h _ _ _ (extremes d m).2] at j
  exact a.antisymm j i

theorem same (h : Derives (typed [] poly v)) (e : A) :
    o.post (term v) e = o.const (K ▹ I) := by
  have a := d.model m
  apply a.ext; intro r; apply a.ext; intro x
  rw [point d m h,m.point,m.const,m.point,m.identity]

omit m

theorem native_eq (f g : Term) (k : ∀ {A : Type} [Nonempty A] {o : Ops A},
    Interprets o s → o.const f = o.const g) : Proves s (.eq f g) := by
  apply (Native.interprets d.collection.base d.bridges
    (p := .eq f g) (by simp [Native.Supported])).mpr
  change Proves s (claim (.eq (.lit f) (.lit g)))
  exact by_models d.collection.base d.collection.wires fun m => k m

theorem open_identity (h : Derives (typed [] poly v)) : Proves s (.eq (term v) (K ▹ (K ▹ I))) := by
  apply native_eq d
  intro A _ o m
  apply (d.model m).ext; intro e
  rw [m.point,m.point,m.const,same d m h]

theorem identity (h : Derives (typed [] poly v)) : Proves s (.eq (closed v) (K ▹ I)) :=
  native_eq d _ _ fun m => (closed_at m _).trans (same d m h _)

end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
