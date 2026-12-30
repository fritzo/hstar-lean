module

public import Hstar.Oracle.SequentLogic
public import Hstar.Oracle.SequentExistence

/-! # Fixed point induction for families of equations

An arbitrary ranked predicate selects pairs of arguments. A program
respects the family if it gives equal outputs on every selected pair.
The predicate and the arguments are independent of the program.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Sequent Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => Basis.hd B
local notation "tl" => Basis.tl B
local notation "comp" => Basis.dot B
local notation "sub" => Basis.sub B
local notation "Q" => Cell U

/-- Universal implication expressed by the absence of counterexamples.
It avoids two superfluous negations in the label. -/
def across (g u : Q) := reject (g.meet u.neg)

theorem across_pull (g u : Q) (t : U) :
    (across g u).pull t = across (g.pull ((B).lift t)) (u.pull ((B).lift t)) := by
  rw [across,across,← neg_pull,← Cell.meet_pull]
  simp only [reject,Cell.pull,(B).under,Basis.lift,Basis.push,Basis.hd,Basis.tl]

/-- At t, for all x satisfying p, t (u x) = t (v x). -/
def respects (p : Q) (u v : U) :=
  across (p.pull hd) (Cell.eq (sub tl (comp u hd)) (sub tl (comp v hd)))

/-- If b preserves this property, its least fixed point has the property.
The bottom function respects every family. -/
def On (r : Q → Q → Prop) (y : U) (p : Q) :=
  ∀ u v b, r (respects p u v) ((respects p u v).pull b) →
    r p (Cell.eq (comp ((B).ap y b) u) (comp ((B).ap y b) v))

def Rule (r : Q → Q → Prop) (y : U) := ∀ p, On r y p

/-- Source arithmetic will only need the instance at rank two. -/
def AtRank (r : Q → Q → Prop) (y : U) (n : (layout U).Label) := ∀ g, On r y ⟨n,g⟩

variable {r : Cell U → Cell U → Prop} (c : Core r) {p q : Cell U} {u v t x : U}
include c

theorem across_iff (p g u : Q) : r p (across g u) ↔ r p (arrow g u).all := by
  rw [across,reject,c.fresh,challenge,Frame.beta,c.universal,arrow,neg_pull,c.negation]
  rfl

theorem respects_iff (p q : Q) (u v : U) :
    r q (respects p u v) ↔ r q (bound p (Cell.eq (sub tl (comp u hd)) (sub tl (comp v hd)))) :=
  across_iff c _ _ _

theorem pull_iff (p q : Q) (u v t : U) :
    r q ((respects p u v).pull t) ↔
      r q ((bound p (Cell.eq (sub tl (comp u hd)) (sub tl (comp v hd)))).pull t) := by
  rw [respects,across_pull,across_iff c,bound,Cell.all_pull,arrow_pull]

theorem applyAt (h : r q ((respects p u v).pull t)) (a : r q (p.pull x)) :
    r q (Cell.eq (sub t (comp u x)) (sub t (comp v x))) := by
  rw [pull_iff c,bound_pull] at h
  have d := c.specializeBound h a
  simp only [Cell.eq_pull,Basis.plug,Basis.lift,
    (B).hd_push,(B).tl_push,(B).assoc,(B).right,(B).distribute] at d
  exact d

theorem proveAt (h : r ((q.pull tl).meet (p.pull hd))
    (Cell.eq (sub (comp t tl) (comp u hd)) (sub (comp t tl) (comp v hd)))) :
    r q ((respects p u v).pull t) := by
  rw [pull_iff c,bound_pull,Cell.eq_pull,Basis.lift,(B).distribute,(B).distribute,
    (B).tl_push,(B).assoc,(B).assoc,(B).hd_push]
  exact c.generalizeBound (c.exchange h)

end Hstar.Observation.Completion.Reflection.FixRespect
