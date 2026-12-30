module

public import Hstar.Oracle.FixRespectFamily
import Hstar.Oracle.GuardedDecoder
import Hstar.Oracle.SequentOrder

/-! # Comparing recursive calls by fixed point induction

The recursion body combines the current output with the result of
the recursive call on a shifted callback. Its binary combiner is arbitrary.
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
local notation "L" => Sequent.fst U
local notation "R" => Sequent.snd U

variable {r : Cell U → Cell U → Prop} (c : Logic r)
variable {p q : Cell U} {y z s u v b m d : U}
include c

private theorem combine {x x' t t' : U} (d : U)
    (h : r p (Cell.eq x x')) (k : r p (Cell.eq t t')) :
    r p (Cell.eq ((B).bin d x t) ((B).bin d x' t')) :=
  Guarded.Machine.chain c (Guarded.Machine.applyTo c (c.congruence h d) t)
    (c.attach (j := fun a f => sub f a) (fun a f w => (B).distribute f a w) k (comp d x'))

/-- The induction rule is only needed for this pair of projections. -/
theorem compare_pair (i : r (respects (family p q) L R) ((respects (family p q) L R).pull b) →
    r (family p q) (Cell.eq (comp ((B).ap y b) L) (comp ((B).ap y b) R)))
    (op : ∀ f, view (comp m f) = comp (view f) (push (comp s hd) tl))
    (layer : ∀ f, sub (comp b tl) f =
      (B).bin d (sub f ((B).ap (B).k z)) (sub tl (comp m f)))
    (base : r p (q.pull ((B).plug ((B).ap (B).k z))))
    (next : r ((p.pull tl).meet q) (q.pull (push (comp s hd) tl)))
    (out : r ((p.pull tl).meet q) (Cell.eq (view u) (view v))) :
    r p (Cell.eq (comp ((B).ap y b) u) (comp ((B).ap y b) v)) := by
  let w := push (push (comp m L) (comp m R)) tl
  have l : comp L w = comp m L := by
    unfold w
    rw [Sequent.fst,(B).assoc,(B).hd_push,(B).hd_push]
  have j : comp R w = comp m R := by
    unfold w
    rw [Sequent.snd,(B).assoc,(B).hd_push,(B).tl_push]
  let a := respects (family p q) L R
  have body : r a (a.pull b) := by
    apply proveAt c.toCore
    have seed := c.pull (atSeed c.toCore base) hd
    rw [Cell.eq_pull,(B).distribute,(B).distribute,(B).constant] at seed
    have more := c.pull (shift c.toCore next op) hd
    rw [Cell.pull_pull] at more
    have recurse := applyAt c.toCore (c.left (a.pull tl) ((family p q).pull hd))
      (c.trans (c.right _ _) more)
    rw [← (B).assoc L,← (B).assoc R,l,j,(B).assoc,(B).assoc] at recurse
    rw [layer,layer]
    exact combine c d (c.trans (c.right _ _) seed) recurse
  have result := c.pull (i body) (push (push u v) (B).i)
  simp only [Cell.eq_pull,Sequent.fst,Sequent.snd,(B).assoc,(B).hd_push,(B).tl_push] at result
  exact c.trans (enter c.toCore out) result

theorem compare (i : On r y (family p q))
    (op : ∀ f, view (comp m f) = comp (view f) (push (comp s hd) tl))
    (layer : ∀ f, sub (comp b tl) f =
      (B).bin d (sub f ((B).ap (B).k z)) (sub tl (comp m f)))
    (base : r p (q.pull ((B).plug ((B).ap (B).k z))))
    (next : r ((p.pull tl).meet q) (q.pull (push (comp s hd) tl)))
    (out : r ((p.pull tl).meet q) (Cell.eq (view u) (view v))) :
    r p (Cell.eq (comp ((B).ap y b) u) (comp ((B).ap y b) v)) :=
  compare_pair c (i L R b) op layer base next out

end Hstar.Observation.Completion.Reflection.FixRespect
