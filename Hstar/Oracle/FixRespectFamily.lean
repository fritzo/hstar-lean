module

public import Hstar.Oracle.FixRespect

/-! # A family of callback pairs sharing one environment

The original assumptions p concern e. The invariant q concerns (x,e).
At ((f,g),e) we require p and agreement of f and g on every such x.
All variables, including the callbacks, range over the original algebra.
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
local notation "push" => Basis.push B
local notation "Q" => Cell U
local notation "L" => Sequent.fst U
local notation "R" => Sequent.snd U

def view (f : U) := sub (comp f tl) hd
def state (e : U) := push hd (comp e tl)

def family (p q : Q) :=
  (p.pull tl).meet (across (q.pull (state tl)) (Cell.eq (view L) (view R)))

variable {r : Cell U → Cell U → Prop} (c : Core r) {p q h : Cell U} {e f g : U}
include c

theorem assemble (hp : r h (p.pull e))
    (d : r ((h.pull tl).meet (q.pull (state e))) (Cell.eq (view f) (view g))) :
    r h ((family p q).pull (push (push f g) e)) := by
  rw [family,Cell.meet_pull,Cell.pull_pull,(B).tl_push,across_pull]
  refine c.pair hp ((across_iff c _ _ _).mpr (c.generalizeAll ?_))
  simp only [Cell.pull_pull,Cell.eq_pull,state,view,Sequent.fst,Sequent.snd,
    Basis.lift,(B).push_dot,(B).distribute,(B).assoc,(B).hd_push,(B).tl_push]
  exact c.introArrow d

theorem enter (d : r ((p.pull tl).meet q) (Cell.eq (view f) (view g))) :
    r p ((family p q).pull (push (push f g) (B).i)) := by
  apply assemble c
  · rw [pull_id]
    exact c.refl _
  have k := c.pull d (repack U)
  simp only [Cell.meet_pull,Cell.pull_pull,Cell.eq_pull,repack,view,(B).distribute,
    (B).assoc,(B).tl_push,(B).hd_push] at k
  rw [state,(B).left]
  exact k

theorem agree (p q : Q) :
    r (((family p q).pull tl).meet (q.pull (state tl))) (Cell.eq (view L) (view R)) := by
  have k := (c.universal _ _).mp ((across_iff c _ _ _).mp (c.right (p.pull tl)
    (across (q.pull (state tl)) (Cell.eq (view L) (view R)))))
  simp only [arrow_pull,Cell.pull_pull,Cell.eq_pull,repack,state,view,(B).push_dot,
    (B).distribute,(B).assoc,(B).tl_push,(B).hd_push] at k
  exact (c.residuate _ _ _).mp k

theorem atSeed {z : U} (base : r p (q.pull ((B).plug ((B).ap (B).k z)))) :
    r (family p q) (Cell.eq (sub L ((B).ap (B).k z)) (sub R ((B).ap (B).k z))) := by
  have k := c.pull (agree c p q) ((B).plug ((B).ap (B).k z))
  have b := c.pull base tl
  simp only [Cell.meet_pull,Cell.pull_pull,Cell.eq_pull,state,view,Basis.plug,(B).push_dot,
    (B).distribute,(B).assoc,(B).tl_push,(B).hd_push,(B).right,pull_id] at k
  rw [Cell.pull_pull,Basis.plug,(B).push_dot,(B).constant,(B).left] at b
  exact c.trans (c.pair (c.refl _) (c.trans (c.left _ _) b)) k

theorem shift {s m : U} (next : r ((p.pull tl).meet q) (q.pull (push (comp s hd) tl)))
    (op : ∀ f, view (comp m f) = comp (view f) (push (comp s hd) tl)) :
    r (family p q) ((family p q).pull (push (push (comp m L) (comp m R)) tl)) := by
  apply assemble c (c.left _ _)
  rw [op,op,← Cell.eq_pull]
  have k := c.pull (agree c p q) (push (comp s hd) tl)
  have n := c.pull next (state tl)
  simp only [Cell.meet_pull,Cell.pull_pull,state,(B).push_dot,(B).assoc,
    (B).tl_push,(B).hd_push] at k n
  exact c.trans (c.pair (c.left _ _) (c.trans (c.meetMono (by
    have l := c.pull (show r (family p q) (p.pull tl) from c.left _ _) tl
    rwa [Cell.pull_pull] at l) (c.refl _)) n)) k

end Hstar.Observation.Completion.Reflection.FixRespect
