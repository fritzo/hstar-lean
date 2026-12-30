module

public import Hstar.Oracle.EnvelopeTerms
public import Hstar.Oracle.EnvelopeLogic
public import Hstar.Oracle.DiagonalCode
import Hstar.Oracle.SwitchProof
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.FlatSorts
public import Hstar.Oracle.SwitchCases

/-! # Every Scott point satisfies the local test on any selected subset
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Hull
open Sequent Shallow
open Hstar.Algebra Loop.Callback
open Delta (Plain Program alphabet red code atPair)
open Formal (first second pointwise push)
open Audit (open_base compose act shared pushed fst_at snd_at)
local notation "B" => Sequent.basis Plain
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "K" => Shallow.Basis.k B
local notation "I" => Shallow.Basis.i B
local notation "ap" => Shallow.Basis.ap B
local notation "comp" => Shallow.Basis.dot B
local notation "sub" => Shallow.Basis.sub B
local notation "conj" => Shallow.Basis.push B
local notation "lift" => Shallow.Basis.lift B
local notation "X" => comp hd tl
local notation "pack" => repack Plain
local notation "D" => Sorts.data (Flat.sorts alphabet Term.j)
local notation "M" => Sorts.holds (Flat.sorts alphabet Term.j) hd
local notation "W" => code Choice.arms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def key : Cell Plain := Cell.eq (code select) (ap K K)
def check : Cell Plain := Cell.eq (code inspect) (code look)
private def arg := push (Choice.arms ◆ first) (push first second)
private def arg' := push first (arg ◆ second)
private def points := push (first ◆ second) first

theorem pick :
    comp (code select) (probe W) = comp (sub (code Choice.test) I) hd := by
  apply red.beta (x := select ◆ arg) (y := pointwise Choice.test .identity ◆ first)
  apply open_base.ext
  intro e
  simp only [arg,compose,select_at,pushed,fst_at,snd_at,shared,Algebra.identity_apply,
    ← Choice.linear,Choice.use_at]

theorem observe :
    comp (code inspect) (lift (probe W)) = comp (view (code Choice.left)) (conj X hd) := by
  apply red.beta (x := inspect ◆ arg') (y := atPair Choice.left ◆ points)
  apply open_base.ext
  intro e
  apply open_base.ext
  intro f
  simp only [arg',arg,points,compose,pushed,inspect_at,Delta.atPair_apply,fst_at,snd_at,
    Choice.left_at,← Choice.linear,Choice.use_at]

theorem point :
    comp (code look) (lift (probe W)) = comp (view (code Choice.right)) (conj X hd) := by
  apply red.beta (x := look ◆ arg') (y := atPair Choice.right ◆ points)
  apply open_base.ext
  intro e
  apply open_base.ext
  intro f
  simp only [arg',arg,points,compose,pushed,look_at,Delta.atPair_apply,fst_at,snd_at,
    Choice.right_at]

theorem member_pack : (M).pull pack = M := by
  change (Cell.eq (U := Plain) ((B).bin (code .j) hd X) X).pull pack = _
  erw [Cell.eq_pull (U := Plain),(B).bin_dot (code .j) hd X,(B).assoc hd,repack,(B).hd_push,(B).tl_push]
  rfl

variable {r : Cell Plain → Cell Plain → Prop} (c : Logic r)
  (w : Loop.Compares r (Flat.callback red).tape)
include c w

theorem selector : r ((D).pull hd) (key.pull (probe W)) := by
  have i := c.pull (Choice.diagonal c w) hd
  erw [Cell.eq_pull (U := Plain) (sub (code Choice.test) I),(B).constant] at i
  erw [key,Cell.eq_pull (U := Plain) (code select),pick,(B).constant]
  exact i

theorem agreement : r (((D).pull hd).meet ((D).pull X)) (check.pull (lift (probe W))) := by
  have i := c.pull (Delta.compare c w Choice.edges Choice.step_left Choice.step_right) (conj X hd)
  erw [Cell.meet_pull,Cell.pull_pull,Cell.pull_pull,Cell.eq_pull (U := Plain) (view (code Choice.left))] at i
  rw [(B).hd_push,(B).tl_push] at i
  erw [check,Cell.eq_pull (U := Plain) (code inspect),observe,point]
  exact i

theorem covers (a : ∀ q, Covers r (names key check M q)) (q : Cell Plain) :
    Covers r ((Flat.sorts alphabet Term.j).matchesOn q) :=
  collect c.toCore (selector c w) (agreement c w) member_pack a q

end Hull

end Hstar.Observation.Completion.Reflection
