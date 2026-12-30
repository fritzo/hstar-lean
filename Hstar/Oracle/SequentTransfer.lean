module

public import Hstar.Oracle.SequentInduction

/-! # Ranked induction by one shared witness
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "comp" => (Basis.dot B)
local notation "unit" => trivialQ U
local notation "pack" => repack U
local notation "Q" => Cell U

theorem advance_pack : comp (advance U) pack = advance U := by
  rw [advance,repack,(B).push_dot,(B).assoc,(B).hd_push,(B).tl_push]

theorem pack_advance : comp pack (advance U) = advance U := by
  rw [advance,repack,(B).push_dot,(B).hd_push,(B).tl_push]

theorem agreement_pack (d q : Q) : (agreement d q).pull pack = agreement d q := by
  change (bound d (iffQuery (test hd) (q.pull ((B).lift tl)))).pull pack =
    bound d (iffQuery (test hd) (q.pull ((B).lift tl)))
  have h : comp ((B).lift tl) ((B).lift pack) = (B).lift tl := by
    rw [show comp ((B).lift tl) ((B).lift pack) = (B).lift (comp tl pack)
      from (B).lift_dot _ _,repack,(B).tl_push]
  simp only [bound_pull,iffQuery,Cell.meet_pull,arrow_pull,test_lift,Cell.pull_pull,h,
    show comp hd pack = hd from (B).fst _ _]

variable {r : Cell U → Cell U → Prop} {d p q u v : Cell U}

namespace Logic
variable (c : Logic r)
include c

theorem inside (h : r p (bound d q)) : r (extend d p) (q.pull pack) :=
  c.trans (c.pair (c.right _ _) (c.left _ _)) ((c.limit _ _ _).mp h)

theorem close (h : r (extend d p) (q.pull pack)) : r p (bound d q) :=
  (c.limit _ _ _).mpr (c.exchange h)

theorem below (h : r p q) : r (extend d p) (extend d q) :=
  c.meetMono (c.refl _) (c.pull h _)

theorem atSeed (a : Constructors r d) (h : r p (bound d q)) :
    r p (q.pull (start U)) := c.specializeBound h (c.trans (c.truth _) a.seed)

theorem atNext (a : Constructors r d) (h : r p (bound d q)) :
    r (extend d p) (q.pull (advance U)) := by
  have e := c.pull (c.inside h) (advance U)
  rw [extend,Cell.meet_pull,Cell.pull_pull,Cell.pull_pull,Cell.pull_pull,
    pack_advance,advance,(B).hd_push,(B).tl_push] at e
  have n := c.pull a.next hd
  rw [Cell.pull_pull] at n
  exact c.trans (c.meetMono n (c.refl _)) e

theorem transfer (a : Constructors r d) (agr : r p (bound d (iffQuery u v)))
    (ind : r p (inductionQuery d u)) : r p (inductionQuery d v) := by
  let t := (p.meet (v.pull (start U))).meet (bound d (arrow v (v.pull (advance U))))
  have hp : r t p := c.trans (c.left _ _) (c.left _ _)
  have eqn := c.trans hp agr
  have eq0 := c.atSeed a eqn
  rw [iffQuery,Cell.meet_pull,arrow_pull,arrow_pull] at eq0
  have zero := c.useArrow (c.trans eq0 (c.right _ _)) (c.trans (c.left _ _) (c.right _ _))
  have here := c.inside eqn
  have next := c.atNext a eqn
  rw [iffQuery,Cell.meet_pull,arrow_pull,arrow_pull] at here next
  have stepV : r t (bound d (arrow v (v.pull (advance U)))) := c.right _ _
  have stepU : r t (bound d (arrow u (u.pull (advance U)))) := by
    have ev := c.inside stepV
    rw [arrow_pull,Cell.pull_pull,advance_pack] at ev
    apply c.close
    rw [arrow_pull,Cell.pull_pull,advance_pack]
    apply c.introArrow
    have l := c.left (extend d t) (u.pull pack)
    exact c.useArrow (c.trans l (c.trans next (c.right _ _))) (c.useArrow (c.trans l ev)
      (c.useArrow (c.trans l (c.trans here (c.left _ _))) (c.right _ _)))
  have allU := c.useArrow (c.useArrow (c.trans hp ind) zero) stepU
  exact c.introArrow (c.introArrow (c.close (c.useArrow
    (c.trans here (c.left _ _)) (c.inside allU))))

theorem induction (a : Constructors r d) (i : Inducts r d)
    (w : Covers r (agreement d q)) : r unit (inductionQuery d q) := by
  apply w
  rw [agreement_pack,induction_pull]
  have h := i hd
  rw [induction_eq] at h
  exact c.transfer a (u := test hd) (c.refl _) (c.trans (c.truth _) h)

end Logic

end Hstar.Observation.Completion.Reflection.Sequent
