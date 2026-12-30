module

public import Hstar.Oracle.FiniteEquations
public import Hstar.Oracle.RecursiveGuard
public import Hstar.Oracle.SequentCalculus
public import Hstar.Oracle.MergeLevels
public import Hstar.Oracle.DiagonalGuard

/-! # Ranked finite programs modulo explicit conversions
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

def conversion (a : Alphabet) : Setoid Term :=
  ⟨Converts a,fun x => .base (.refl x),fun h => h.symm,fun h i => h.trans i⟩

abbrev Program (a : Alphabet) := Quotient (conversion a)

def code (a : Alphabet) (x : Term) : Program a := Quotient.mk (conversion a) x

theorem code_eq (a : Alphabet) (x y : Term) : code a x = code a y ↔ Converts a x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (conversion a) x y h⟩

variable {a : Alphabet}

def ap (x y : Program a) := Quotient.liftOn₂ x y (fun u v => code a (u ▹ v))
  (fun _ _ _ _ e f => (code_eq a _ _).mpr (.ap e f))

def dot (x y : Program a) := ap (ap (code a .b) x) y
def sub (x y : Program a) := ap (ap (code a .s) x) y

variable (a)

def base (a : Alphabet) : Basis (Program a) where
  ap := ap
  dot := dot
  sub := sub
  le := Eq
  i := code a .identity
  k := code a .k
  ci := ap (code a .c) (code a .identity)
  pr := code a .pair
  unc := code a unc
  bot := code a .bottom
  top := code a .top
  zero := code a a.z
  inr := code a a.s
  add := code a .bottom
  mul := code a .bottom
  natCast := code a .bottom
  natTest := code a .bottom
  natGuard := code a .bottom
  le_refl _ := rfl
  left x := Quotient.inductionOn x fun u => (code_eq a _ _).mpr (.base (.left u))
  right x := Quotient.inductionOn x fun u => (code_eq a _ _).mpr (.base (.right u))
  assoc x y z :=
    Quotient.inductionOn₃ x y z fun u v w => (code_eq a _ _).mpr (.base (.assoc u v w))
  distribute x y z := Quotient.inductionOn₃ x y z fun u v w =>
    (code_eq a _ _).mpr (.base (.distribute u v w))
  constant x y := Quotient.inductionOn₂ x y fun u v => (code_eq a _ _).mpr (.base (.constant u v))
  fst x y := Quotient.inductionOn₂ x y fun u v => (code_eq a _ _).mpr (.base (.fst u v))
  snd x y := Quotient.inductionOn₂ x y fun u v => (code_eq a _ _).mpr (.base (.snd u v))
  under x y := Quotient.inductionOn₂ x y fun u v => (code_eq a _ _).mpr (.under u v)

instance frame : Sequent.Frame (Program a) where
  b := (base a).byFolds (code a a.fold)
  layout := .ranked
  merge m n := code a (Merge.merge m n)
  drop x y := Quotient.inductionOn₂ x y fun u v => (code_eq a _ _).mpr (.base (.drop u v))
  beta x := Quotient.inductionOn x fun u => (code_eq a _ _).mpr (.beta u)

instance (n : ℕ) : OfNat (Sequent.layout (Program a)).Label n := ⟨n⟩

instance : HAdd (Sequent.layout (Program a)).Label ℕ (Sequent.layout (Program a)).Label :=
  ⟨Nat.add⟩

instance : Sequent.Linear (Sequent.layout (Program a)) := Sequent.ranked

local notation "B" => Sequent.basis (Program a)

def recursion : Sequent.Recursion B where
  fold := code a a.fold
  prev := code a a.prev
  tag := code a (a.inspect .top)
  back := code a (a.inspect .identity)
  iter := ⟨rfl,rfl,Sequent.Frame.drop⟩
  tagSeed := (code_eq a _ _).mpr .tagSeed
  tagNext := (code_eq a _ _).mpr .tagNext
  cancel := (code_eq a _ _).mpr .cancel
  previous := (code_eq a _ _).mpr .previous
  seed f b x := Quotient.inductionOn₃ f b x fun u v w =>
    (code_eq a _ _).mpr (.seed u v w)
  next f b x y := by
    induction f, b, x using Quotient.inductionOn₃ with
    | _ u v w =>
      exact Quotient.inductionOn y fun t => (code_eq a _ _).mpr (.next u v w t)

def choiceTest : Sequent.Cell (Program a) :=
  Sequent.Cell.eq ((B).dot (code a a.choose) (B).hd) ((B).dot (B).ci (B).tl)

def someDirect (p : Sequent.Cell (Program a)) : Sequent.Cell (Program a) :=
  Sequent.Cell.neg ⟨p.rank+1,(B).ap (B).unc p.body⟩

def guardAt : GuardStyle → Sequent.Cell (Program a)
  | .fold => Sequent.Cell.eq (code a (a.choose ◆ a.compareTerm)) (B).ci
  | .fixed => Sequent.Cell.eq (code a (a.choose ◆ a.fixedTerm)) (B).ci
  | .witness => Sequent.existsArg (choiceTest a)
  | .direct => someDirect a (choiceTest a)

def guardCell := guardAt a a.style

theorem guard_rank : (guardAt a .fold).rank = 0 ∧ (guardAt a .fixed).rank = 0 ∧
    (guardAt a .witness).rank = 4 ∧ (guardAt a .direct).rank = 2 :=
  ⟨rfl,rfl,rfl,rfl⟩

def Proves := Sequent.Derive (code a a.prev) (guardCell a)

open Power (Ctx Pred)

/-- The compiler uses the split equations as finite conversion
rules. Soundness requires their validity, translation does not. -/
theorem full {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Proves a (Sequent.context (guardCell a) Γ) ((Sequent.language (guardCell a)).translate p) :=
  Sequent.full (recursion a) (guardCell a) d

end Hstar.Observation.Completion.Reflection.Finite
