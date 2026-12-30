module

public import Hstar.Oracle.FixRespect
public import Hstar.Oracle.LoopAction
import Hstar.Oracle.FixRespectStream
import Hstar.Oracle.GuardedTranslation
import Hstar.Oracle.LoopGrowth
import Hstar.Oracle.LoopRead
import Hstar.Oracle.SequentTransfer
import Hstar.Oracle.SourceTranslation

/-! # One fixed guard rank suffices for source arithmetic

The only induction needed before comprehension compares two programs.
Its context has rank two and its invariant is a conjunction of two
equations. Thus the guard on the family of callbacks also has rank two.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open LocalData (Syntax tags term)
open Reflection.Finite (Alphabet Program code)
open Loop (Reduction Base stream tape sorts atom)
open Sequent
/-- Move the data restriction inside the antecedent, then reject a
single witness of failure. This replaces two nested implications. -/
theorem compact {U : Type} [Frame U] {r : Cell U → Cell U → Prop} (c : Core r)
    (p d q t : Cell U) :
    r p (bound d (arrow q t)) ↔ r p (across ((d.pull (basis U).hd).meet q) t) := by
  rw [c.limit,arrow_pull,c.residuate,across_iff c,c.universal,arrow_pull,Cell.meet_pull,
    Cell.pull_pull,show (basis U).dot (basis U).hd (repack U) = (basis U).hd from
      (basis U).fst _ _,c.residuate]
  constructor
  · intro k
    exact c.trans (c.pair (c.pair (c.left _ _) (c.trans (c.right _ _) (c.left _ _)))
      (c.trans (c.right _ _) (c.right _ _))) k
  intro k
  exact c.trans (c.pair (c.trans (c.left _ _) (c.left _ _))
    (c.pair (c.trans (c.left _ _) (c.right _ _)) (c.right _ _))) k

variable {a : Alphabet} {op : Term} {r : Cell (Syntax a) → Cell (Syntax a) → Prop}
local notation "T" => term a
local notation "B" => basis (Syntax a)
local notation "D" => Base.guard (stream a) a
local notation "R" => term a (tape a)
local notation "I" => Shallow.Basis.i (basis (Syntax a))
local notation "comp" => Shallow.Basis.dot (basis (Syntax a))
local notation "hd" => Shallow.Basis.hd (basis (Syntax a))
local notation "tl" => Shallow.Basis.tl (basis (Syntax a))
local notation "pack" => repack (Syntax a)
local notation "go" => Sequent.advance (Syntax a)
local notation "init" => Sequent.start (Syntax a)
local notation "G" => sorts a op
variable (e : Reduction a) (c : Logic r) (i : AtRank (fun x y : Cell (Program (tags a)) => r x y)
  (code (tags a) .leastFixedPoint) 2)
include e c i

private theorem specialize {p q : Cell (Syntax a)} (hp : p.rank = (2 : ℕ)) (hq : q.rank = (0 : ℕ))
    (u v : Syntax a) (seed : r p (q.pull init))
    (advance : r ((p.pull tl).meet q) (q.pull go))
    (agrees : r ((p.pull tl).meet q) (Cell.eq (Loop.call a u) (Loop.call a v))) :
    r p (Cell.eq (comp R u) (comp R v)) := by
  have l : Logic (fun x y : Cell (Program (tags a)) => r x y) :=
    ⟨⟨c.refl,c.trans,c.pull,c.left,c.right,c.pair,c.fresh,c.equation,c.other⟩,c.identity,c.replace⟩
  let f := family (p : Cell (Program (tags a))) q
  have h : f.rank = (2 : ℕ) := by
    change Nat.max p.rank (Nat.max q.rank 1 + 1) = 2
    rw [hp,hq]
    rfl
  have j := i f.body
  rw [← h] at j
  exact invariantOn e.beta l p q (T a.z) (T a.s) u v j seed advance agrees

theorem equation (f g : Syntax a) :
    r (trivialQ (Syntax a)) (inductionQuery D (Cell.eq f g)) := by
  let q := Cell.eq f g
  let more := across (((D).pull hd).meet q) (q.pull go)
  have short (p : Cell (Syntax a)) : r p (bound D (arrow q (q.pull go))) ↔ r p more :=
    compact c.toCore _ _ _ _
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
    have e' := (c.limit _ _ _).mp ((short h).mpr (c.right _ _))
    rw [arrow_pull,Cell.pull_pull,advance_pack] at e'
    have y := c.pull (e.growth c).next hd
    rw [Cell.pull_pull] at y
    unfold t
    rw [Cell.meet_pull _ _ go,Cell.pull_pull,Cell.pull_pull,pack_advance,
      show comp hd go = comp (B).inr hd from (B).fst _ _]
    have d := c.trans (c.right (h.pull tl) t) (c.left _ _)
    exact c.pair (c.trans d y) (c.useArrow (c.trans (c.pair (c.left _ _) d) e')
      (c.trans (c.right _ _) (c.right _ _)))
  let u := (B).ap (B).unc f
  let v := (B).ap (B).unc g
  have agrees : r ((h.pull tl).meet t) ((Cell.eq f g).pull pack) :=
    c.trans (c.right _ _) (c.right _ _)
  rw [Cell.eq_pull,repack,← Frame.beta,← Frame.beta] at agrees
  have outputs := specialize e c i (p := h) (q := t) rfl rfl u v seed advance agrees
  have z := c.pull outputs tl
  rw [Cell.eq_pull,(B).assoc,(B).assoc] at z
  apply c.introArrow
  apply c.introArrow
  have cut : r (((trivialQ (Syntax a)).meet (q.pull init)).meet
      (bound D (arrow q (q.pull go)))) h :=
    c.pair (c.left _ _) ((short _).mp (c.right _ _))
  apply c.trans cut
  apply c.close
  rw [Cell.eq_pull,repack,← Frame.beta,← Frame.beta]
  exact e.recover c (c.left _ _) (c.trans (c.right _ _) z)

theorem compileTwo (w : Loop.Collects (stream a) a (atom op) r) {Γ : Power.Ctx}
    {p : Power.Source.Formula Γ} (u : Power.Source.Proof [] p) :
    r ((G).env Γ) ((G).lang.translate p.encode) := by
  have m : (G).Initial r :=
    equation e c i ((B).bin (T op) hd (comp I tl)) (comp I tl)
  exact Guarded.Iteration.sorted (s := G) c (e.growth c) (e.reads c) m (Loop.cover op c w) u.compile

end Hstar.Observation.Completion.Reflection.FixRespect
