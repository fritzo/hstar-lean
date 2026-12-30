module

public import Hstar.Oracle.FreshInduction

/-! # From one zero-set induction to every ranked predicate

Agreement transfers the seed and the step in opposite directions.
Coverage then discharges the witness, which has stayed fixed throughout
the proof. No uniform operation for forming a predicate is used.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow
open Shallow.Basis (concrete)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)

theorem advance_pack (s : Completion) : comp (advance s) pack = advance s := by
  rw [advance,pack,push_comp,assoc,hd_push,tl_push]

theorem pack_advance (s : Completion) : comp pack (advance s) = advance s := by
  rw [advance,pack,push_comp,hd_push,tl_push]

theorem agreement_pack (d q : Query) : (agreement d q).pull pack = agreement d q := by
  change (bound d (iffQuery (test hd) (q.pull (concrete.lift tl)))).pull pack =
    bound d (iffQuery (test hd) (q.pull (concrete.lift tl)))
  have h : comp (concrete.lift tl) (concrete.lift pack) = concrete.lift tl := by
    rw [show comp (concrete.lift tl) (concrete.lift pack) = concrete.lift (comp tl pack)
      from concrete.lift_dot _ _,pack,tl_push]
  simp only [bound_pull,iffQuery,Query.meet_pull,arrow_pull,test_lift,Query.pull_pull,h,
    show comp hd pack = hd from concrete.fst _ _]

variable {r : Query → Query → Prop} {d p q u v : Query} {z s k : Completion}

namespace Logic
variable (c : Logic r)
include c

theorem inside (h : r p (bound d q)) : r (extend d p) (q.pull pack) :=
  c.trans (c.pair (c.right _ _) (c.left _ _)) ((c.limit _ _ _).mp h)

theorem close (h : r (extend d p) (q.pull pack)) : r p (bound d q) :=
  (c.limit _ _ _).mpr (c.exchange h)

theorem below (h : r p q) : r (extend d p) (extend d q) :=
  c.meetMono (c.refl _) (c.pull h _)

theorem atSeed (a : Constructors r d z s) (h : r p (bound d q)) :
    r p (q.pull (start z)) := c.specializeBound h (c.trans (c.truth _) a.seed)

theorem atNext (a : Constructors r d z s) (h : r p (bound d q)) :
    r (extend d p) (q.pull (advance s)) := by
  have e := c.pull (c.inside h) (advance s)
  rw [extend,Query.meet_pull,Query.pull_pull,Query.pull_pull,Query.pull_pull,
    pack_advance,advance,hd_push,tl_push] at e
  have n := c.pull a.next hd
  rw [Query.pull_pull] at n
  exact c.trans (c.meetMono n (c.refl _)) e

theorem transfer (a : Constructors r d z s) (agr : r p (bound d (iffQuery u v)))
    (ind : r p (inductionQuery d z s u)) : r p (inductionQuery d z s v) := by
  let t := (p.meet (v.pull (start z))).meet (bound d (arrow v (v.pull (advance s))))
  have hp : r t p := c.trans (c.left _ _) (c.left _ _)
  have eqn := c.trans hp agr
  have eq0 := c.atSeed a eqn
  rw [iffQuery,Query.meet_pull,arrow_pull,arrow_pull] at eq0
  have zero := c.useArrow (c.trans eq0 (c.right _ _)) (c.trans (c.left _ _) (c.right _ _))
  have here := c.inside eqn
  have next := c.atNext a eqn
  rw [iffQuery,Query.meet_pull,arrow_pull,arrow_pull] at here next
  have stepV : r t (bound d (arrow v (v.pull (advance s)))) := c.right _ _
  have stepU : r t (bound d (arrow u (u.pull (advance s)))) := by
    have ev := c.inside stepV
    rw [arrow_pull,Query.pull_pull,advance_pack] at ev
    apply c.close
    rw [arrow_pull,Query.pull_pull,advance_pack]
    apply c.introArrow
    have l := c.left (extend d t) (u.pull pack)
    exact c.useArrow (c.trans l (c.trans next (c.right _ _))) (c.useArrow (c.trans l ev)
      (c.useArrow (c.trans l (c.trans here (c.left _ _))) (c.right _ _)))
  have allU := c.useArrow (c.useArrow (c.trans hp ind) zero) stepU
  exact c.introArrow (c.introArrow (c.close (c.useArrow
    (c.trans here (c.left _ _)) (c.inside allU))))

theorem induction (a : Constructors r d z s) (i : Inducts r d z s k)
    (w : Covers r (agreement d q)) : r unit (inductionQuery d z s q) := by
  apply w
  rw [agreement_pack,induction_pull]
  have h := i hd
  rw [induction_eq] at h
  exact c.transfer a (u := test hd) (c.refl _) (c.trans (c.truth _) h)

end Logic
end Hstar.Observation.Completion.Reflection.Small
