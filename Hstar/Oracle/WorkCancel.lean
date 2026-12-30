module

public import Hstar.Oracle.PolarScott

/-! # Strict cancellation suffices for the negative observation on generated data
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Cancel
open Orthogonal Sequent Shallow
open Hstar.Algebra Loop.Callback
open Delta (Plain Program alphabet red code atPair)
local notation "B" => Sequent.basis Plain
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "K" => Shallow.Basis.k B
local notation "ap" => Shallow.Basis.ap B
local notation "comp" => Shallow.Basis.dot B
local notation "sub" => Shallow.Basis.sub B
local notation "conj" => Shallow.Basis.push B
local notation "X" => comp hd tl
local notation "D" => Sorts.data (Flat.sorts alphabet Flat.boxed)

local notation "Z" => ap K (Shallow.Basis.bot B)
local notation "A" => ap K (Shallow.Basis.top B)
local notation "H" => comp tl tl
local notation "T" => view (U := Plain) (code Delta.same)

local notation "W" => code bright
local notation "strong" => Cell.eq (comp (code Term.div) (sub hd A)) A
local notation "strictQ" => Cell.eq (sub hd Z) Z
local notation "equalQ" => Cell.eq (looking hd X) (looking hd H)
def guardQ := ((equalQ).meet strictQ).meet strong
def active := (Cell.eq (sub hd A) Z).neg

variable {r : Cell Plain → Cell Plain → Prop} (c : Logic r)
include c

theorem reduced (n : r active strong) (k : r guardQ (Cell.eq X H)) :
    r (premise.meet strictQ) (Cell.eq (sub hd A) Z) := by
  apply c.reductio
  have l := c.left premise strictQ
  have m := c.left (premise.meet strictQ) active
  have h := c.pair (c.trans m (c.trans l (c.left _ _))) (c.trans m (c.right _ _))
  have j := c.trans (c.pair h (c.trans (c.right _ _) n)) k
  exact c.trans (c.pair (c.trans m (c.trans l (c.right _ _))) j) (c.clash _)

theorem miss (w : Loop.Compares r (Flat.callback red).tape)
    (n : r active strong) (k : r guardQ (Cell.eq X H)) :
    r ((((D).pull X).meet ((D).pull hd)).meet (Cell.eq X hd).neg) (zero (comp W X) hd) := by
  have e := c.pull (reduced c n k) (conj T (conj tl hd))
  simp only [premise,looking,Cell.meet_pull,neg_pull,Cell.eq_pull,Basis.bin,
    (B).assoc,(B).hd_push,(B).tl_push,(B).distribute,(B).constant] at e
  erw [(B).assoc (code .b),(B).hd_push] at e
  have h := c.trans (c.pair (c.meetMono (Delta.leibniz c w) (c.refl (Cell.eq tl hd).neg))
    (c.trans (c.left _ _) (Delta.strictness c w))) e
  erw [← bright_eq] at h
  have t := c.pull h (conj hd X)
  erw [Cell.meet_pull,Cell.meet_pull,Cell.pull_pull,Cell.pull_pull,neg_pull,Cell.eq_pull (U := Plain) tl hd,
    Cell.eq_pull (U := Plain) (sub (comp W tl) hd),(B).distribute,(B).assoc W,
    (B).hd_push,(B).tl_push,(B).constant] at t
  exact t

end Cancel

end Hstar.Observation.Completion.Reflection.Work
