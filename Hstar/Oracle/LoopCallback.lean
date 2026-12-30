module

public import Hstar.Oracle.GuardedDecoder
public import Hstar.Oracle.SequentInduction
import Hstar.Oracle.SequentTransfer

/-! # Reading an orbit in an arbitrary sequent representation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Sequent Sequent.Guarded
open Shallow
variable {U : Type} [Frame U]
local notation "Q" => Cell U
local notation "B" => basis U
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "sub" => Shallow.Basis.sub B
local notation "I" => Shallow.Basis.i B
local notation "init" => Sequent.start U
local notation "go" => Sequent.advance U
local notation "pack" => repack U

/-- A callback comparison derives equality along an orbit from an invariant. -/
def Compares (r : Q → Q → Prop) (tape : U) :=
  ∀ (p q : Q) (u v : U), r p (q.pull init) →
    r ((p.pull tl).meet q) (q.pull go) →
    r ((p.pull tl).meet q) (Cell.eq (sub (comp u tl) hd) (sub (comp v tl) hd)) →
    r p (Cell.eq (comp tape u) (comp tape v))

variable (U) in
/-- All the program equations needed by the orbit argument. -/
structure Callback where
  machine : Machine U
  observer : U
  tape : U
  branch : U
  post : U
  turn : ∀ x u, sub (comp observer x) u = sub (comp tape u) x
  box : ∀ x u, sub (comp (B).ci x) u = sub u x
  kernel : ∀ u, comp tape ((B).ap (B).k u) = (B).ap (B).k ((B).ap tape u)
  decode : (B).ap tape (comp machine.decoder (B).inr) = (B).ap tape machine.right
  zeroEq : comp observer (B).zeroT = comp (B).ci (B).zeroT
  head : observer = comp branch machine.decoder
  tail : comp branch machine.right = comp post observer
  push : comp post (B).ci = comp (B).ci (B).inr

namespace Callback
variable (e : Callback U) {r : Cell U → Cell U → Prop} (c : Logic r) {p : Cell U}
local notation "O" => Callback.observer e
local notation "R" => Callback.tape e
local notation "D" => Cell.eq O (Shallow.Basis.ci B)
include c

theorem get {x : U} (h : r p ((D).pull x)) (u : U) :
    r p (Cell.eq (sub (comp R u) x) (sub u x)) := by
  rw [Cell.eq_pull] at h
  have d := Machine.applyTo c h u
  rwa [e.turn,e.box] at d

theorem recover {x u v : U} (h : r p ((D).pull x))
    (d : r p (Cell.eq (comp R u) (comp R v))) :
    r p (Cell.eq (sub u x) (sub v x)) :=
  Machine.chain c (Machine.flipEq c (e.get c h u))
    (Machine.chain c (Machine.applyTo c d x) (e.get c h v))

theorem extract (u : U) : r D (Cell.eq (comp ((B).ap R u) I) u) := by
  have d : r D ((D).pull I) := by rw [pull_id]; exact c.refl _
  have z := e.get c d ((B).ap (B).k u)
  rw [e.kernel,e.machine.applyConst,e.machine.applyConst,(B).right u] at z
  exact z

theorem reads : Reads r D e.machine := by
  have x := e.extract c (comp e.machine.decoder (B).inr)
  rw [e.decode] at x
  exact Machine.chain c (Machine.flipEq c x) (e.extract c e.machine.right)

theorem growth : Growth r D where
  seed := by
    rw [Cell.eq_pull,e.zeroEq]
    exact c.identity _ _
  next := by
    rw [Cell.eq_pull]
    have g := c.congruence (e.reads c) e.branch
    have p := c.congruence (c.refl D) e.post
    rw [show comp O (B).inr = comp e.branch (comp e.machine.decoder (B).inr) by
      rw [e.head,(B).assoc]]
    rw [e.tail] at g
    rw [e.push] at p
    exact Machine.chain c g p

variable (w : Compares r e.tape)
include w

/-- Any invariant certifies the equation on every observed point. -/
theorem conclude {q : Q} (f g : U) (base : r p (q.pull init))
    (step : r ((p.pull tl).meet q) (q.pull go))
    (agrees : r ((p.pull tl).meet q) ((Cell.eq f g).pull pack)) :
    r p (bound D (Cell.eq f g)) := by
  let u := (B).ap (B).unc f
  let v := (B).ap (B).unc g
  rw [Cell.eq_pull,repack,← Frame.beta,← Frame.beta] at agrees
  have outputs : r p (Cell.eq (comp R u) (comp R v)) :=
    w p q u v base step agrees
  have z := c.pull outputs tl
  rw [Cell.eq_pull,(B).assoc,(B).assoc] at z
  apply c.close
  rw [Cell.eq_pull,repack,← Frame.beta,← Frame.beta]
  exact e.recover c (c.left _ _) (c.trans (c.right _ _) z)

theorem equation (f g : U) :
    r (trivialQ U) (inductionQuery D (Cell.eq f g)) := by
  let q := Cell.eq f g
  let more := bound D (arrow q (q.pull go))
  let h := ((trivialQ U).meet (q.pull init)).meet more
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

end Callback
end Loop

end Hstar.Observation.Completion.Reflection
