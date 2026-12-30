module

public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Finite equational conversion for the proof compiler

The indices of proofs can be taken modulo a generated congruence on
finite combinator expressions. No equality test on completed programs
is a premise of conversion. Only the equations used in substitution
and the constant branch of the fold interpretation are needed.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Formal
open Shallow Generation DataTerms
open Shallow.Basis (concrete)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def pointwise (x y : Term) := Term.s ▹ x ▹ y
def first := Term.c ▹ Term.identity ▹ Term.k
def second := Term.c ▹ Term.identity ▹ (Term.k ▹ Term.identity)
def push (x y : Term) := pointwise (Term.pair ◆ x) y

/-- Derivations of conversion, including congruence under application. -/
inductive Converts : Term → Term → Prop where
  | refl (x) : Converts x x
  | symm {x y} : Converts x y → Converts y x
  | trans {x y z} : Converts x y → Converts y z → Converts x z
  | ap {x y u v} : Converts x y → Converts u v → Converts (x ▹ u) (y ▹ v)
  | left (x) : Converts (Term.identity ◆ x) x
  | right (x) : Converts (x ◆ Term.identity) x
  | assoc (x y z) : Converts ((x ◆ y) ◆ z) (x ◆ y ◆ z)
  | distribute (x y z) : Converts (pointwise x y ◆ z) (pointwise (x ◆ z) (y ◆ z))
  | constant (x y) : Converts ((Term.k ▹ x) ◆ y) (Term.k ▹ x)
  | fst (x y) : Converts (first ◆ push x y) x
  | snd (x y) : Converts (second ◆ push x y) y
  | drop (x y) : Converts (pointwise (Term.k ◆ x) y) x
  | zero (x) : Converts (Term.bottom ▹ x) Term.bottom
  | zeroComp (x) : Converts (Term.bottom ◆ x) Term.bottom


theorem Converts.sound {x y} (h : Converts x y) : value x = value y := by
  induction h with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => rw [value_app,value_app,i,j]
  | left x => rw [value_comp]; exact concrete.left _
  | right x => rw [value_comp]; exact concrete.right _
  | assoc => simp only [value_comp]; exact concrete.assoc _ _ _
  | distribute =>
    simp only [pointwise,value_comp,value_app]
    exact concrete.distribute _ _ _
  | constant => simp only [value_comp,value_app]; exact concrete.constant _ _
  | fst =>
    simp only [first,push,pointwise,value_comp,value_app]
    exact concrete.fst _ _
  | snd =>
    simp only [second,push,pointwise,value_comp,value_app]
    exact concrete.snd _ _
  | drop =>
    simp only [pointwise,value_comp,value_app]
    exact (iterations (value .k) (value .k) (value .k)).drop _ _
  | zero => rw [value_app,value_bot,bot_apply]
  | zeroComp =>
    rw [value_comp,value_bot]
    apply ext_app
    intro t
    rw [comp_apply,bot_apply,bot_apply]

def conversion : Setoid Term :=
  ⟨Converts,Converts.refl,fun h => h.symm,fun h i => h.trans i⟩

abbrev Program := Quotient conversion
def code (x : Term) : Program := Quotient.mk conversion x

theorem code_eq (x y : Term) : code x = code y ↔ Converts x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ conversion x y h⟩

noncomputable def run (p : Program) : Completion := Quotient.liftOn p value (fun _ _ h => Converts.sound h)

def ap (x y : Program) := Quotient.liftOn₂ x y (fun u v => code (u ▹ v))
  (fun _ _ _ _ a b => (code_eq _ _).mpr (.ap a b))
def dot (x y : Program) := ap (ap (code .b) x) y
def sub (x y : Program) := ap (ap (code .s) x) y

theorem run_ap (x y : Program) : run (ap x y) = app (run x) (run y) :=
  Quotient.inductionOn₂ x y value_app

theorem run_dot (x y : Program) : run (dot x y) = comp (run x) (run y) := by
  rw [dot,run_ap,run_ap]
  rfl

theorem run_sub (x y : Program) : run (sub x y) = concrete.sub (run x) (run y) := by
  rw [sub,run_ap,run_ap]
  rfl

theorem zero (x : Program) : ap (code .bottom) x = code .bottom :=
  Quotient.inductionOn x fun u => (code_eq _ _).mpr (.zero u)

theorem zeroComp (x : Program) : dot (code .bottom) x = code .bottom :=
  Quotient.inductionOn x fun u => (code_eq _ _).mpr (.zeroComp u)

/-- Unused fields of the older basis are interpreted by equality or
bottom. The two arithmetic operations are filled in by folds below. -/
def base (z s : Program) : Basis Program where
  ap := ap
  dot := dot
  sub := sub
  le := Eq
  i := code .identity
  k := code .k
  ci := ap (code .c) (code .identity)
  pr := code .pair
  unc := code .bottom
  bot := code .bottom
  top := code .top
  zero := z
  inr := s
  add := code .bottom
  mul := code .bottom
  natCast := code .bottom
  natTest := code .bottom
  natGuard := code .bottom
  le_refl _ := rfl
  left x := Quotient.inductionOn x fun u => (code_eq _ _).mpr (.left u)
  right x := Quotient.inductionOn x fun u => (code_eq _ _).mpr (.right u)
  assoc x y z := Quotient.inductionOn₃ x y z fun u v w => (code_eq _ _).mpr (.assoc u v w)
  distribute x y z := Quotient.inductionOn₃ x y z fun u v w =>
    (code_eq _ _).mpr (.distribute u v w)
  constant x y := Quotient.inductionOn₂ x y fun u v => (code_eq _ _).mpr (.constant u v)
  fst x y := Quotient.inductionOn₂ x y fun u v => (code_eq _ _).mpr (.fst u v)
  snd x y := Quotient.inductionOn₂ x y fun u v => (code_eq _ _).mpr (.snd u v)
  under x y := by rw [zero,zeroComp,zero]

def fold (k : Program) := ap (code .leastFixedPoint) (ap (code Splits.stepTerm) k)

theorem run_fold (k : Program) : run (fold k) = Splits.fold (run k) := by
  rw [fold,run_ap,run_ap]
  rfl

def basis (z s k : Program) := (base z s).byFolds (fold k)

theorem iterates (z s k : Program) : Iterates (basis z s k) (fold k) :=
  ⟨rfl,rfl,fun x y => Quotient.inductionOn₂ x y fun u v => (code_eq _ _).mpr (.drop u v)⟩

end Hstar.Observation.Completion.Reflection.Formal
