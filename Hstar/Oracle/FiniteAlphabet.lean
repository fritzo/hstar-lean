module

public import Hstar.Oracle.FiniteConversion
public import Hstar.Oracle.FreshOrbit
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Explicit terms for the data and binding operations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "C" => embed (Algebra.denote Term.c)

inductive GuardStyle where
  | fold | fixed | witness | direct

structure Alphabet where
  z : Term
  s : Term
  k : Term
  style : GuardStyle := .fold
  extra : Term → Term → Prop := fun _ _ => False

/-- Other equality rules may already have identified some programs. -/
structure Alphabet.Valid (a : Alphabet) : Prop
    extends Splits (value a.z) (value a.s) (value a.k) where
  sound : ∀ {x y}, a.extra x y → value x = value y

def unc := Term.c ◆ curry
def bin (f x y : Term) := pointwise (f ◆ x) y

def Alphabet.fold (a : Alphabet) := Term.leastFixedPoint ▹ (Splits.stepTerm ▹ a.k)
def Alphabet.prev (a : Alphabet) := shift a.k ◆ (dispatch ▹ Term.bottom)
def Alphabet.inspect (a : Alphabet) (t : Term) := DataTerms.cases .bottom t ◆ a.k
def Alphabet.orbitTerm (a : Alphabet) :=
  (Term.c ▹ Term.identity ▹ a.z) ◆ (Term.closure ▹ shift a.s)
def Alphabet.choose (a : Alphabet) := Term.c ▹ (selectorTerm ▹ a.orbitTerm)

variable (a : Alphabet)

theorem unc_at (p x y : Completion) : app (app (app (value unc) p) x) y = app p (pair y x) := by
  rw [unc,value_comp,comp_apply,Merge.value_curry]
  change app (app (app C (app Horn.curryConsumer p)) x) y = _
  rw [tran_apply,Horn.curry_at]

theorem value_point (x y : Term) :
    value (pointwise x y) = concrete.sub (value x) (value y) := by
  rw [pointwise,value_app,value_app]
  rfl

theorem value_push (x y : Term) : value (push x y) = concrete.push (value x) (value y) := by
  rw [push,value_point,value_comp]
  rfl

theorem value_bin (f x y : Term) :
    value (bin f x y) = concrete.bin (value f) (value x) (value y) := by
  rw [bin,value_point,value_comp]
  rfl

theorem value_fold : value a.fold = Splits.fold (value a.k) := by
  rw [Alphabet.fold,value_app,value_app]
  rfl

theorem value_prev : value a.prev = Small.previous (value a.k) := by
  simp only [Alphabet.prev,shift,value_comp,value_app,value_bot]
  rfl

theorem value_inspect (t : Term) :
    value (a.inspect t) = Splits.inspect (value a.k) BOT (value t) := by
  simp only [Alphabet.inspect,DataTerms.cases,value_comp,value_app,value_bot]
  rfl

theorem value_orbit : value a.orbitTerm = orbit (value a.z) (value a.s) := by
  simp only [Alphabet.orbitTerm,shift,value_comp,value_app]
  rfl

theorem value_choose : value a.choose = app C (guard (orbit (value a.z) (value a.s))) := by
  rw [Alphabet.choose,value_app,value_app,value_orbit]
  rfl

theorem under (x y : Term) :
    value ((unc ▹ x) ◆ y) = value (unc ▹ (x ◆ push first (y ◆ second))) := by
  apply ext_app
  intro t
  apply ext_app
  intro u
  simp only [value_comp,value_app,comp_apply,unc_at,value_push,Merge.value_first,
    Merge.value_second,push_at,hd_pair,tl_pair]

theorem beta (x : Term) :
    value (pointwise ((unc ▹ x) ◆ second) first) = value (x ◆ push first second) := by
  apply ext_app
  intro w
  rw [Merge.point_at,value_comp,comp_apply,value_app,unc_at,value_comp,comp_apply,Merge.pair_at]

end Hstar.Observation.Completion.Reflection.Finite
