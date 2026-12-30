module

public import Hstar.Oracle.PolarLogic
public import Hstar.Oracle.DiagonalProof
public import Hstar.Oracle.DiagonalPrinciple
import Hstar.Oracle.AuditPrograms

/-! # Scott data are closed under double orthogonality relative to the data
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Orthogonal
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
local notation "D" => Sorts.data (Flat.sorts alphabet Flat.boxed)
local notation "M" => Sorts.holds (Flat.sorts alphabet Flat.boxed) hd
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp


local notation "Z" => ap K (Shallow.Basis.bot B)
local notation "A" => ap K (Shallow.Basis.top B)
local notation "H" => comp tl tl
local notation "T" => view (U := Plain) (code Delta.same)
local notation "bin" => Shallow.Basis.bin B

def bright := pointwise (Term.c ◆ Delta.same) (Term.k ▹ .top)
local notation "W" => code bright

theorem bright_eq :
    sub (comp W tl) hd = sub T A := by
  apply red.beta (x := atPair bright) (y := pointwise (atPair Delta.same) (.k ▹ .top))
  apply open_base.ext
  intro e
  simp only [bright,atPair,shared,compose,act,Algebra.c_apply,Algebra.k_apply]

theorem diagonal_eq :
    sub (comp W hd) hd = sub (comp (sub (code Delta.same) I) hd) A := by
  apply red.beta (x := pointwise (bright ◆ first) first)
    (y := pointwise (pointwise Delta.same .identity ◆ first) (.k ▹ .top))
  apply open_base.ext
  intro e
  simp only [bright,shared,compose,act,Algebra.c_apply,Algebra.k_apply,Algebra.identity_apply]

def looking (t x : Plain) := bin (code .b) t (comp (B).ci x)
def premise := (Cell.eq (looking hd X) (looking hd H)).meet (Cell.eq X H).neg
def conclusion : Cell Plain := Cell.eq (sub hd A) (sub hd Z)

variable {r : Cell Plain → Cell Plain → Prop} (c : Logic r)

include c in
theorem instance_of (a : r premise conclusion) :
    r ((Cell.eq (Delta.observe (code Delta.same) tl) (Delta.observe (code Delta.same) hd)).meet
      (Cell.eq tl hd).neg) (Cell.eq (sub T A) (sub T Z)) := by
  have e := c.pull a (conj T (conj tl hd))
  simp only [premise,conclusion,looking,Cell.meet_pull,neg_pull,Cell.eq_pull,Basis.bin,
    (B).assoc,(B).hd_push,(B).tl_push,(B).distribute,(B).constant] at e
  erw [(B).assoc (code .b),(B).hd_push] at e
  exact e

theorem member_pack : (M).pull pack = M := by
  change (Cell.eq (U := Plain) ((B).bin (code Flat.boxed) hd X) X).pull pack = _
  erw [Cell.eq_pull (U := Plain),(B).bin_dot (code Flat.boxed) hd X,(B).assoc hd,repack,(B).hd_push,(B).tl_push]
  rfl


variable (w : Loop.Compares r (Flat.callback red).tape)
include c w

theorem hit : r ((D).pull hd) (Cell.eq (sub (comp W hd) hd) A) := by
  have i := c.pull (Delta.diagonal c w) hd
  erw [Cell.eq_pull (U := Plain) (sub (code Delta.same) I),(B).constant] at i
  have e := Guarded.Machine.applyTo c i A
  erw [(Flat.callback red).machine.applyConst,(B).left] at e
  rw [diagonal_eq]
  exact e

theorem miss (a : r premise conclusion) :
    r ((((D).pull X).meet ((D).pull hd)).meet (Cell.eq X hd).neg) (zero (comp W X) hd) := by
  have j := c.trans (c.meetMono (Delta.leibniz c w) (c.refl _)) (instance_of c a)
  have h := Guarded.Machine.chain c j (c.trans (c.left _ _) (Delta.strictness c w))
  erw [← bright_eq] at h
  have t := c.pull h (conj hd X)
  erw [Cell.meet_pull,Cell.meet_pull,Cell.pull_pull,Cell.pull_pull,neg_pull,Cell.eq_pull (U := Plain) tl hd,
    Cell.eq_pull (U := Plain) (sub (comp W tl) hd),(B).distribute,(B).assoc W,
    (B).hd_push,(B).tl_push,(B).constant] at t
  exact t

theorem covers (a : r premise conclusion) (i : ∀ q, Covers r (names M q)) (q : Cell Plain) :
    Covers r ((Flat.sorts alphabet Flat.boxed).matchesOn q) :=
  fun _ t => i _ _ (c.trans (c.pull
    (match_all c (hit c w) (miss c w a) member_pack q) pack) t)

end Orthogonal

end Hstar.Observation.Completion.Reflection
