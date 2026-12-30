module

public import Hstar.Oracle.PolarLogic
import Hstar.Oracle.GuardedDecoder

/-! # Relative comprehension by naming the annihilator of a predicate
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Annihil
open Orthogonal (zero)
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

def skip (U : Type) [Frame U] :=
  let b := basis U
  b.lift (b.dot b.tl b.tl)

def tests (q : Q) := (arrow (q.pull (skip U)) (zero X hd)).all
def names (q : Q) := (iffQuery (zero X hd) (tests q)).all

def ask (w : U) := conj (comp w hd) tl

variable {r : Cell U → Cell U → Prop} (c : Logic r)
variable {d m p q : Cell U} {w : U}

theorem probe_eq (w : U) :
    comp (lift tl) (plug (comp w hd)) = ask w := by
  rw [Basis.plug,Basis.lift,(B).push_dot,(B).hd_push,(B).assoc,(B).tl_push,(B).right]
  rfl

theorem drop_eq (w : U) :
    comp (skip U) (lift (ask w)) = lift (comp tl tl) := by
  simp only [skip,ask,Basis.lift,(B).push_dot,(B).hd_push,(B).assoc,(B).tl_push]

theorem tests_eq (w : U) (q : Q) :
    (tests q).pull (ask w) =
      (arrow (q.pull (lift (comp tl tl))) (zero (comp w X) hd)).all := by
  rw [tests,Cell.all_pull,arrow_pull,Cell.pull_pull,drop_eq,zero,Cell.eq_pull,
    (B).distribute,(B).assoc hd tl,show comp tl (lift (ask w)) = comp (ask w) tl from (B).snd _ _,← (B).assoc hd,
    ask,(B).hd_push,(B).assoc w,show comp hd (lift (conj (comp w hd) tl)) = hd from (B).fst _ _,(B).constant]
  rfl

include c

theorem diagonal
    (hit : r (d.pull hd) (Cell.eq (sub (comp w hd) hd) A))
    (i : r p (d.pull hd))
    (h : r p ((tests ((d.pull hd).meet q.neg)).pull (ask w))) :
    r p (q.pull (lift tl)) := by
  apply c.reductio
  rw [tests_eq] at h
  have t := c.atTerm h hd
  rw [arrow_pull,Cell.pull_pull,zero,Cell.eq_pull,(B).distribute,Basis.plug,
    (B).assoc w,(B).assoc hd tl,(B).tl_push,(B).right,(B).hd_push,(B).constant] at t
  have j : comp (lift (comp tl tl)) (conj hd I) = lift tl := by
    simp only [Basis.lift,(B).push_dot,(B).hd_push,(B).assoc,(B).tl_push,(B).right]
  rw [j,Cell.meet_pull,Hull.head_eq,neg_pull] at t
  have u := c.trans (c.left p (q.pull (lift tl)).neg) i
  have v := c.useArrow (c.trans (c.left _ _) t) (c.pair u (c.right _ _))
  exact Guarded.Machine.chain c (Guarded.Machine.flipEq c v) (c.trans u hit)

theorem off
    (miss : r (((d.pull X).meet (d.pull hd)).meet (Cell.eq X hd).neg)
      (zero (comp w X) hd))
    (i : r p (d.pull hd)) (j : r p (q.pull (lift tl))) :
    r p ((tests ((d.pull hd).meet q.neg)).pull (ask w)) := by
  rw [tests_eq]
  apply c.generalizeAll
  apply c.introArrow
  have z := c.pull i tl
  rw [Cell.pull_pull] at z
  rw [Cell.meet_pull,Cell.pull_pull _ hd,show comp hd (lift (comp tl tl)) = hd from (B).fst _ _]
  apply c.trans _ miss
  apply c.pair
  · exact c.pair (c.trans (c.left _ _) z) (c.trans (c.right _ _) (c.left _ _))
  have u := c.pull (c.trans j (c.twice _)) tl
  rw [← neg_pull q] at u
  exact c.trans (c.pair (c.trans (c.left _ _) u)
    (c.trans (c.right _ _) (c.right _ _))) (Orthogonal.different c q.neg)

omit c in
theorem observe_eq (w : U) :
    (zero X hd).pull (ask w) = zero X (comp w hd) := by
  rw [zero,Cell.eq_pull,(B).distribute,(B).assoc,ask,(B).tl_push,(B).hd_push,(B).constant]
  rfl

omit c in
theorem restore (u : U) :
    comp (lift tl) (lift (conj u tl)) = lift tl := by
  simp only [Basis.lift,(B).push_dot,(B).hd_push,(B).assoc,(B).tl_push]

theorem match_all
    (hit : r (d.pull hd) (Cell.eq (sub (comp w hd) hd) A))
    (miss : r (((d.pull X).meet (d.pull hd)).meet (Cell.eq X hd).neg)
      (zero (comp w X) hd))
    {u : U} (e : sub (comp u tl) hd = sub X (comp w hd)) (q : Q) :
    r (names ((d.pull hd).meet q.neg)) ((agreement d q).pull (conj u tl)) := by
  rw [agreement,bound_pull,iffQuery,Cell.meet_pull,arrow_pull,arrow_pull,
    Cell.pull_pull,restore,zeros,Cell.eq_pull,(B).distribute,(B).assoc hd tl,
    show comp tl (lift (conj u tl)) = comp (conj u tl) tl from (B).snd _ _,
    ← (B).assoc hd,(B).hd_push,show comp hd (lift (conj u tl)) = hd from (B).fst _ _,
    e,(B).constant]
  apply c.generalizeBound
  have i := c.right (d.pull hd) ((names ((d.pull hd).meet q.neg)).pull tl)
  conv_rhs at i => rw [names,Cell.all_pull]
  have v := c.atTerm i (comp w hd)
  conv_rhs at v => rw [Cell.pull_pull,probe_eq,iffQuery,Cell.meet_pull,arrow_pull,arrow_pull,observe_eq]
  apply c.pair <;> apply c.introArrow
  · exact diagonal c hit (c.trans (c.left _ _) (c.left _ _))
      (c.useArrow (c.trans (c.trans (c.left _ _) v) (c.left _ _)) (c.right _ _))
  exact c.useArrow (c.trans (c.trans (c.left _ _) v) (c.right _ _))
    (off c miss (c.trans (c.left _ _) (c.left _ _)) (c.right _ _))

theorem collect
    (hit : r (d.pull hd) (Cell.eq (sub (comp w hd) hd) A))
    (miss : r (((d.pull X).meet (d.pull hd)).meet (Cell.eq X hd).neg)
      (zero (comp w X) hd))
    {u : U} (e : sub (comp u tl) hd = sub X (comp w hd))
    (a : ∀ q, Covers r (names q)) : Collection r d := by
  intro q b h
  apply a ((d.pull hd).meet q.neg)
  have j := c.pull h (conj u tl)
  rw [Cell.pull_pull,Cell.pull_pull,(B).tl_push,repack,(B).push_dot,(B).hd_push,(B).tl_push] at j
  have k := c.pull (c.trans (match_all c hit miss e q) j) pack
  rwa [Cell.pull_pull,repack,(B).tl_push] at k

end Annihil

end Hstar.Observation.Completion.Reflection
