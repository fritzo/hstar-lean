module

public import Hstar.Oracle.EnvelopeLogic
import Hstar.Oracle.GuardedDecoder
import Hstar.Oracle.SequentOrder

/-! # Arithmetic comprehension from double orthogonality and a discrete domain
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Orthogonal
open Sequent Shallow
variable {U : Type} [Frame U]
local notation "B" => Sequent.basis U
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "lift" => Shallow.Basis.lift B
local notation "sub" => Shallow.Basis.sub B
local notation "plug" => Shallow.Basis.plug B
local notation "I" => Shallow.Basis.i B
local notation "pack" => Sequent.repack U
local notation "Q" => Cell U
local notation "X" => comp hd tl
local notation "Z" => Shallow.Basis.ap B (Shallow.Basis.k B) (Shallow.Basis.bot B)
local notation "A" => Shallow.Basis.ap B (Shallow.Basis.k B) (Shallow.Basis.top B)

def zero (f x : U) := Cell.eq (sub f x) Z

def closed (q : Q) :=
  (arrow (arrow (q.pull (Hull.skip U)) (zero X hd)).all (zero hd X)).all

def names (m q : Q) := (iffQuery m (closed q)).all

variable {r : Cell U → Cell U → Prop} (c : Logic r)
variable {d m p q : Cell U} {w : U}

theorem inside : comp (lift tl) tl = comp (Hull.skip U) (plug X) := by
  simp only [Hull.skip,Basis.lift,Basis.plug,(B).push_dot,(B).hd_push,(B).assoc,
    (B).tl_push,(B).right]

theorem apply_probe (w : U) : comp (Hull.skip U) (lift (Hull.probe w)) =
    lift (comp tl tl) := by
  simp only [Hull.skip,Hull.probe,Sequent.repack,Basis.lift,(B).push_dot,(B).hd_push,(B).assoc,
    (B).tl_push]

include c
theorem extensive (q : Q) : r (q.pull (lift tl)) (closed q) := by
  apply c.generalizeAll
  apply c.introArrow
  have u := c.atTerm (c.right ((q.pull (lift tl)).pull tl)
    (arrow (q.pull (Hull.skip U)) (zero X hd)).all) X
  rw [arrow_pull,Cell.pull_pull _ (Hull.skip U),← inside,zero,Cell.eq_pull,(B).distribute,Basis.plug,
    (B).assoc,(B).tl_push,(B).right,(B).hd_push,(B).constant] at u
  rw [Cell.pull_pull] at u
  rw [Cell.pull_pull]
  exact c.useArrow u (c.left _ _)

theorem different (q : Q) :
    r (((q.pull (lift tl)).neg.pull tl).meet (q.pull (lift (comp tl tl))))
      (Cell.eq X hd).neg := by
  have e := c.substitute X hd (q.pull (lift (comp tl (comp tl tl))))
  simp only [Cell.pull_pull,Basis.plug,Basis.lift,(B).push_dot,(B).hd_push,(B).assoc,
    (B).tl_push,(B).right] at e
  rw [neg_pull,Cell.pull_pull,c.negation]
  simp only [Basis.lift,(B).push_dot,(B).assoc]
  exact c.trans (c.pair (c.trans (c.left _ _) (c.left _ _))
    (c.trans (c.pair (c.right _ _) (c.trans (c.left _ _) (c.right _ _))) e)) (c.clash _)

theorem identify
    (hit : r (d.pull hd) (Cell.eq (sub (comp w hd) hd) A))
    (miss : r (((d.pull X).meet (d.pull hd)).meet (Cell.eq X hd).neg)
      (zero (comp w X) hd))
    (i : r p (d.pull hd)) (h : r p ((closed ((d.pull hd).meet q)).pull pack)) :
    r p (q.pull (lift tl)) := by
  apply c.reductio
  rw [closed,Cell.all_pull] at h
  have j := c.atTerm h (comp w hd)
  rw [Cell.pull_pull,Hull.probe_eq,arrow_pull,Cell.all_pull,arrow_pull,Cell.pull_pull,
    apply_probe] at j
  have k : r (p.meet (q.pull (lift tl)).neg) (zero (comp w hd) hd) := by
    have t := c.trans (c.left p (q.pull (lift tl)).neg) j
    unfold zero at t
    rw [Cell.eq_pull _ _ (Hull.probe w),Hull.probe,(B).distribute,(B).assoc,
      (B).hd_push,(B).tl_push,repack,(B).hd_push,(B).constant] at t
    refine c.useArrow t ?_
    apply c.generalizeAll
    apply c.introArrow
    have z := c.pull i tl
    rw [Cell.pull_pull] at z
    rw [Cell.meet_pull,Cell.meet_pull,Cell.pull_pull _ hd,show comp hd (lift (comp tl tl)) = hd from (B).fst _ _]
    conv_rhs => unfold Basis.lift
    have dw : comp hd (comp tl (conj hd (comp (conj (comp w hd) pack) tl))) = comp w X := by
      rw [(B).tl_push,← (B).assoc,(B).hd_push,(B).assoc]
    erw [Cell.eq_pull,(B).distribute,(B).assoc hd tl,dw,(B).hd_push,(B).constant]
    apply c.trans _ miss
    exact c.pair (c.pair (c.trans (c.trans (c.left _ _) (c.left _ _)) z)
      (c.trans (c.right _ _) (c.left _ _)))
      (c.trans (c.pair (c.trans (c.left _ _) (c.right _ _))
        (c.trans (c.right _ _) (c.right _ _))) (different c q))
  exact Guarded.Machine.chain c (c.reverse k) (c.trans (c.trans (c.left _ _) i) hit)

theorem match_all
    (hit : r (d.pull hd) (Cell.eq (sub (comp w hd) hd) A))
    (miss : r (((d.pull X).meet (d.pull hd)).meet (Cell.eq X hd).neg)
      (zero (comp w X) hd))
    (v : m.pull pack = m) (q : Q) :
    r (names m ((d.pull hd).meet q)) (bound d (iffQuery m (q.pull (lift tl)))) := by
  apply c.generalizeBound
  have a := (c.universal _ _).mp (c.refl (iffQuery m (closed ((d.pull hd).meet q))).all)
  conv_rhs at a => rw [iffQuery,Cell.meet_pull,arrow_pull,arrow_pull,v]
  have i := c.trans (c.right (d.pull hd) _) a
  apply c.pair <;> apply c.introArrow
  · exact identify c hit miss (c.trans (c.left _ _) (c.left _ _))
      (c.useArrow (c.trans (c.trans (c.left _ _) i) (c.left _ _)) (c.right _ _))
  have j := c.pull (extensive c ((d.pull hd).meet q)) pack
  rw [Hull.first_eq,Cell.meet_pull,Hull.head_eq] at j
  exact c.useArrow (c.trans (c.trans (c.left _ _) i) (c.right _ _))
    (c.trans (c.pair (c.trans (c.left _ _) (c.left _ _)) (c.right _ _)) j)

end Orthogonal

end Hstar.Observation.Completion.Reflection
