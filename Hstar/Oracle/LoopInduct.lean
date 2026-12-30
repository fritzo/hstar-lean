module

import Hstar.Oracle.SequentTransfer
public import Hstar.Oracle.LoopConversion
import Hstar.Oracle.LoopGrowth
import Hstar.Oracle.LoopRead

/-! # Deriving every equational induction from one comparison rule
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Hstar.Algebra
open LocalData (tags term)
open Reflection.Finite (Alphabet Program)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
variable {a : Alphabet}

open LocalData (Syntax machine)
open Sequent Sequent.Guarded
local notation "T" => term a
local notation "B" => basis (Syntax a)
local notation "D" => Base.guard (stream a) a
local notation "O" => term a (Base.observer (stream a))
local notation "R" => term a (tape a)
local notation "I" => Shallow.Basis.i (basis (Syntax a))
local notation "comp" => Shallow.Basis.dot (basis (Syntax a))
local notation "sub" => Shallow.Basis.sub (basis (Syntax a))
local notation "Q" => Cell (Syntax a)
variable {r : Cell (Syntax a) → Cell (Syntax a) → Prop} {p : Cell (Syntax a)}
variable (e : Reduction a) (c : Logic r)

local notation "hd" => Shallow.Basis.hd (basis (Syntax a))
local notation "tl" => Shallow.Basis.tl (basis (Syntax a))
local notation "pack" => repack (Syntax a)
local notation "go" => Sequent.advance (Syntax a)
local notation "init" => Sequent.start (Syntax a)
variable (w : Invariant (stream a) a r)

namespace Reduction

include e c w

/-- The invariant may have arbitrary rank. The claim it certifies has rank zero. -/
theorem conclude {q : Q} (f g : Syntax a) (base : r p (q.pull init))
    (step : r ((p.pull tl).meet q) (q.pull go))
    (agrees : r ((p.pull tl).meet q) ((Cell.eq f g).pull pack)) :
    r p (bound D (Cell.eq f g)) := by
  let u := (B).ap (B).unc f
  let v := (B).ap (B).unc g
  rw [Cell.eq_pull,repack,← Frame.beta,← Frame.beta] at agrees
  have outputs : r p (Cell.eq (comp R u) (comp R v)) :=
    w p q (T a.z) (T a.s) u v base step agrees
  have z := c.pull outputs tl
  rw [Cell.eq_pull,(B).assoc,(B).assoc] at z
  apply c.close
  rw [Cell.eq_pull,repack,← Frame.beta,← Frame.beta]
  exact e.recover c (c.left _ _) (c.trans (c.right _ _) z)

theorem equation (f g : Syntax a) :
    r (trivialQ (Syntax a)) (inductionQuery D (Cell.eq f g)) := by
  let q := Cell.eq f g
  let more := bound D (arrow q (q.pull go))
  let h := ((trivialQ (Syntax a)).meet (q.pull init)).meet more
  let t := ((D).pull hd).meet (q.pull pack)
  have seed : r h (t.pull init) := by
    have j : comp pack init = init := by
      rw [repack,Sequent.start,Shallow.Basis.plug,(B).push_dot,(B).hd_push,(B).tl_push]
    unfold t
    rw [Cell.meet_pull,Cell.pull_pull,Cell.pull_pull,j,Sequent.start,Shallow.Basis.plug,
      (B).hd_push]
    exact c.pair (c.trans (c.truth _) (e.growth c).seed)
      (c.trans (c.left _ _) (c.right _ _))
  have advance : r ((h.pull tl).meet t) (t.pull go) := by
    have e' := (c.limit _ _ _).mp (show r h more from c.right _ _)
    rw [arrow_pull,Cell.pull_pull,advance_pack] at e'
    have y := c.pull (e.growth c).next hd
    rw [Cell.pull_pull] at y
    unfold t
    rw [Cell.meet_pull _ _ go,Cell.pull_pull,Cell.pull_pull,pack_advance,
      show comp hd go = comp (B).inr hd from (B).fst _ _]
    have d := c.trans (c.right (h.pull tl) t) (c.left _ _)
    exact c.pair (c.trans d y) (c.useArrow (c.trans (c.pair (c.left _ _) d) e')
      (c.trans (c.right _ _) (c.right _ _)))
  exact c.introArrow (c.introArrow (e.conclude c w f g seed advance
    (c.trans (c.right _ _) (c.right _ _))))

end Reduction

end Loop

end Hstar.Observation.Completion.Reflection
