module

public import Hstar.Oracle.SequentLanguage

/-! # Recovering comprehension by specializing a local test at each data point
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Hull
open Sequent Shallow
variable {U : Type} [Frame U]
local notation "B" => Sequent.basis U
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "lift" => Shallow.Basis.lift B
local notation "pack" => Sequent.repack U
local notation "Q" => Cell U

/-- From the context with a point and a candidate name, also add a probe
and a second point. Read the original query on that second point. -/
def skip (U : Type) [Frame U] :=
  let b := basis U
  b.lift (b.dot b.tl (b.dot b.tl b.tl))

def expose (key check q : Q) :=
  let allY := (arrow (q.pull (skip U)) check).all
  (arrow key (arrow allY ((q.pull (lift tl)).pull tl))).all

def row (key check m q : Q) :=
  (arrow (q.pull (lift tl)) m).meet (arrow m (expose key check q))

def names (key check m q : Q) := (row key check m q).all

def probe (w : U) := conj (comp w hd) pack

variable {r : Cell U → Cell U → Prop} (c : Core r)
variable {d key check m q : Cell U} {w : U}
local notation "X" => comp hd tl

theorem probe_eq (w : U) : comp (lift pack) ((B).plug (comp w hd)) = probe w := by
  rw [Basis.plug,Basis.lift,(B).push_dot,(B).hd_push,(B).assoc,(B).tl_push,(B).right]
  rfl

theorem first_eq (q : Q) : (q.pull (lift tl)).pull pack = q.pull (lift tl) := by
  rw [Cell.pull_pull,Basis.lift,(B).push_dot,repack,(B).hd_push,(B).assoc,(B).tl_push]

theorem head_eq (d : Q) : (d.pull hd).pull (lift tl) = d.pull hd := by
  rw [Cell.pull_pull,Basis.lift,(B).hd_push]

theorem second_eq (w : U) : comp hd (comp (skip U) (lift (probe w))) = hd := by
  simp only [skip,Basis.lift,← (B).assoc,(B).hd_push]

include c

theorem identify
    (l : r (d.pull hd) (key.pull (probe w)))
    (j : r ((d.pull hd).meet (d.pull X)) (check.pull (lift (probe w))))
    {p : Q} (i : r p (d.pull hd))
    (a : r p ((expose (U := U) key check ((d.pull hd).meet q)).pull pack)) :
    r p (q.pull (lift tl)) := by
  unfold expose at a
  rw [Cell.all_pull] at a
  have u := c.atTerm a (comp w hd)
  rw [Cell.pull_pull,probe_eq,arrow_pull,arrow_pull,Cell.all_pull,arrow_pull,
    Cell.pull_pull,Cell.pull_pull,probe,(B).tl_push,first_eq,Cell.meet_pull _ _ (lift tl),head_eq] at u
  have t := c.useArrow u (c.trans i l)
  refine c.trans (c.useArrow t ?_) (c.right _ _)
  apply c.generalizeAll
  apply c.introArrow
  have k := second_eq w
  unfold probe at k
  rw [Cell.meet_pull,Cell.pull_pull,k]
  have z := c.pull i tl
  rw [Cell.pull_pull] at z
  exact c.trans (c.pair (c.trans (c.right _ _) (c.left _ _))
    (c.trans (c.left _ _) z)) j

theorem match_all (l : r (d.pull hd) (key.pull (probe w)))
    (j : r ((d.pull hd).meet (d.pull X)) (check.pull (lift (probe w))))
    (v : m.pull pack = m) (q : Q) :
    r (names (U := U) key check m ((d.pull hd).meet q)) (bound d (iffQuery m (q.pull (lift tl)))) := by
  apply c.generalizeBound
  have a := (c.universal _ _).mp (c.refl (row key check m ((d.pull hd).meet q)).all)
  conv_rhs at a => rw [row,Cell.meet_pull,arrow_pull,arrow_pull,first_eq,v,Cell.meet_pull,head_eq]
  have i := c.trans (c.right (d.pull hd) _) a
  apply c.pair <;> apply c.introArrow
  · exact identify c l j (c.trans (c.left _ _) (c.left _ _))
      (c.useArrow (c.trans (c.trans (c.left _ _) i) (c.right _ _)) (c.right _ _))
  exact c.useArrow (c.trans (c.trans (c.left _ _) i) (c.left _ _))
    (c.pair (c.trans (c.left _ _) (c.left _ _)) (c.right _ _))

theorem collect (l : r (d.pull hd) (key.pull (probe w)))
    (j : r ((d.pull hd).meet (d.pull X)) (check.pull (lift (probe w))))
    (v : m.pull pack = m) (a : ∀ z, Covers r (names (U := U) key check m z)) (q : Q) :
    Covers r (bound d (iffQuery m (q.pull (lift tl)))) :=
  fun _ t => a _ _ (c.trans (c.pull (match_all c l j v q) pack) t)

end Hull

end Hstar.Observation.Completion.Reflection
