module

public import Hstar.Oracle.DiagonalStep
public import Hstar.Oracle.DiagonalGrid
public import Hstar.Oracle.FlatCallback
public import Hstar.Oracle.LoopArithmetic
import Hstar.Oracle.AuditPrograms

/-! # Reading the simultaneous successor laws in the observation calculus
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Delta
open Hstar.Algebra Sequent Loop.Callback
open Formal (pointwise push first second)
open Audit (open_base compose act shared binary pushed)
open Loop.Ground (setup scott scott_decoder reduction)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

abbrev alphabet := setup scott []
theorem red : Loop.Reduction alphabet := reduction scott_decoder
abbrev Program := LocalData.Syntax alphabet
abbrev Plain := Flat.Bare Program
abbrev code (t : Term) : Program := LocalData.term alphabet t

local notation "B" => Sequent.basis Plain
local notation "comp" => Shallow.Basis.dot B
local notation "init" => Sequent.start Plain
local notation "go" => Sequent.advance Plain
local notation "seed" => Shallow.Basis.zeroT B
local notation "next" => Shallow.Basis.inr B
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "Z" => Term.k
local notation "N" => Term.inr
local notation "startT" => push (Term.k ▹ Term.k) Term.identity
local notation "goT" => push (Term.inr ◆ first) second
local notation "seedT" => Term.k ▹ Term.k

def atPair (f : Term) := pointwise (f ◆ second) first

theorem atPair_apply (f : Term) (x y : Audit.Open) :
    v(atPair f) ⬝ (v(.pair) ⬝ y ⬝ x) = v(f) ⬝ x ⬝ y := by
  rw [atPair,shared,compose,Audit.snd_at,Audit.fst_at]

variable {f g op : Term}

theorem Edges.origin (e : Edges f g) :
    comp (view (comp (code f) seed)) init = comp (view (comp (code g) seed)) init := by
  apply red.beta (x := atPair (f ◆ seedT) ◆ startT) (y := atPair (g ◆ seedT) ◆ startT)
  apply open_base.ext
  intro x
  simp only [compose,pushed,atPair_apply,act,Algebra.k_apply,e.corner]

theorem Edges.across (e : Edges f g) :
    comp (view (comp (code f) seed)) go = comp (view (comp (code g) seed)) go := by
  apply red.beta (x := atPair (f ◆ seedT) ◆ goT) (y := atPair (g ◆ seedT) ◆ goT)
  apply open_base.ext
  intro x
  simp only [compose,pushed,atPair_apply,act,Algebra.k_apply,e.left]

theorem Edges.down (e : Edges f g) :
    comp (view (comp (code f) next)) init = comp (view (comp (code g) next)) init := by
  apply red.beta (x := atPair (f ◆ N) ◆ startT) (y := atPair (g ◆ N) ◆ startT)
  apply open_base.ext
  intro x
  simp only [compose,pushed,atPair_apply,act,Algebra.k_apply,e.right]

theorem Steps.eq (e : Steps f op) :
    comp (view (comp (code f) next)) go = comp (code op) (view (code f)) := by
  apply red.beta (x := atPair (f ◆ N) ◆ goT) (y := op ◆ atPair f)
  apply open_base.ext
  intro x
  rw [compose,pushed,atPair_apply,compose,compose,compose,e,atPair,shared,compose]

local notation "reader" => Flat.callback red
local notation "D" => Cell.eq (Loop.Callback.observer reader) (Shallow.Basis.ci B)
variable {r : Cell Plain → Cell Plain → Prop}
  (c : Logic r) (w : Loop.Compares r (Flat.callback red).tape)
include c w

theorem compare (e : Edges f g) (i : Steps f op) (j : Steps g op) :
    r (((D).pull tl).meet ((D).pull hd)) (Cell.eq (view (code f)) (view (code g))) :=
  (reader).square c w (code f) (code g) (code op) e.origin e.across e.down i.eq j.eq

end Delta

end Hstar.Observation.Completion.Reflection
