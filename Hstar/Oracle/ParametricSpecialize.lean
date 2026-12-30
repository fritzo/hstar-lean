module

public import Hstar.Oracle.FreeGuardPrinciple
public import Hstar.Oracle.ParametricField
public import Hstar.Oracle.FlatTarget
import Hstar.Oracle.AuditPrograms

/-! # Specialization of a fixed test to any chosen pair of program parameters
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform
open Delta (alphabet Program code red)
open Parametric (field field_at)
open Formal (first second push)
open Audit (compose act shared pushed open_base fst_at snd_at)
open Hstar.Algebra
open LocalData (Syntax term)
open Reflection.Finite (Alphabet)
local notation "B" => Sequent.basis Program
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "ap" => Shallow.Basis.ap B
local notation "K" => Shallow.Basis.k B
local notation "I" => Shallow.Basis.i B
local notation "lift" => Shallow.Basis.lift B
local notation "conj" => Shallow.Basis.push B
local infixr:60 " ◆ " => Term.comp
local infixl:70 " ▹ " => Term.app

def insert (p w : Program) := conj (ap K p) (conj (ap K w) I)

def skip (a : Alphabet) :=
  let b := basis (Syntax a)
  b.lift (b.dot b.tl (b.dot b.tl b.tl))

def cast (f : Term) := push first (f ◆ second)
def args (p w : Term) := push (.k ▹ p) (push (.k ▹ w) .identity)
def pairGuard (p w : Term) :=
  let q := Choice.inspect ▹ (Choice.use ▹ w)
  let e := Spell.atom (.c ▹ p) .box
  let secondTest := Spell.atom (p ◆ (Finite.unc ▹ q)) (p ◆ (.k ▹ .box))
  push e secondTest

theorem field_eq (p w : Program) :
    comp (code field) (lift (lift (insert p w))) = comp (Domain.guard alphabet p w) hd := by
  refine Quotient.inductionOn₂ p w ?_
  intro x y
  apply red.beta (x := field ◆ cast (cast (args x y))) (y := pairGuard x y ◆ first)
  apply open_base.ext
  intro e
  simp only [cast,args,compose,pushed,field_at,fst_at,snd_at,act,Algebra.k_apply,pairGuard,
    Spell.atom,Term.box]

theorem skip_eq (p w : Program) :
    comp (skip alphabet) (lift (lift (insert p w))) = lift tl := by
  simp only [skip,Shallow.Basis.lift,insert,(B).push_dot,(B).assoc,(B).hd_push,
    (B).tl_push,(B).left]

theorem member_eq (p w : Program) :
    comp (member alphabet .j) (lift (lift (insert p w))) = member alphabet .j := by
  simp only [member,Shallow.Basis.lift,(B).atom_dot,(B).bin_dot,(B).assoc,
    (B).hd_push,(B).tl_push]
  erw [← (B).assoc hd _ tl,(B).hd_push]

end Uniform

end Flat

end Hstar.Observation.Completion.Reflection
