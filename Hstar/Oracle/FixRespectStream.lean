module

public import Hstar.Oracle.AuditFresh
public import Hstar.Oracle.FixRespectFamily
public import Hstar.Oracle.LoopStream
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.FixRespectCompare

/-! # The stream invariant from fixed point induction

This derivation uses open combinatory conversion. It needs no decoding
equation and makes no assumptions on the values of the data programs.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Hstar.Algebra Sequent
open Audit (open_base act compose shared pushed binary)
open Formal (first second pointwise push)
open LocalData (tags)
open Reflection.Finite (Alphabet Program code)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {a : Alphabet}
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "T" => code (tags a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "sub" => Shallow.Basis.sub B
local notation "Y" => T Term.leastFixedPoint

def rotate (dec : Term) := Term.c ◆ (Term.c ▹ dec)
def update (s : U) := (B).ap (T (Term.c ▹ Term.b)) s
def body (z s : U) := (B).ap ((B).ap (T (Loop.step ▹ a.k)) z) s

variable (beta : ∀ {x y : Term}, (Algebra.denote x : Audit.Open) = Algebra.denote y →
  code (tags a) x = code (tags a) y)
include beta

theorem update_eq (s f : U) :
    view (comp (update s) f) = comp (view f) (Loop.forward a s) := by
  refine Quotient.inductionOn₂ s f ?_
  intro u g
  apply beta (x := pointwise (((Term.c ▹ Term.b ▹ u) ◆ g) ◆ second) first)
    (y := pointwise (g ◆ second) first ◆ push (u ◆ first) second)
  apply open_base.ext
  intro t
  rw [shared,compose,compose,act,act,Algebra.c_apply,Algebra.b_apply,compose,shared,
    compose,pushed,Audit.snd_at,Audit.fst_at,compose]

theorem body_eq (z s f : U) :
    sub (comp (body z s) tl) f =
      (B).bin (T (rotate a.k)) (sub f ((B).ap (B).k z)) (sub tl (comp (update s) f)) := by
  refine Quotient.inductionOn₃ z s f ?_
  intro u v g
  apply beta (x := pointwise ((Loop.step ▹ a.k ▹ u ▹ v) ◆ second) g)
    (y := Finite.bin (rotate a.k) (pointwise g (Term.k ▹ u))
      (pointwise second ((Term.c ▹ Term.b ▹ v) ◆ g)))
  apply open_base.ext
  intro t
  apply open_base.ext
  intro i
  rw [shared,compose,act,act,act,Loop.step_at,binary,shared,act,Algebra.k_apply,
    shared,compose,act,act,Algebra.c_apply,rotate,compose,act,Algebra.c_apply,Algebra.c_apply]

theorem reader_eq (z s : U) :
    (Loop.stream a).reader a z s = (B).ap Y (body z s) := by
  refine Quotient.inductionOn₂ z s ?_
  intro u v
  exact beta (x := Loop.scan a.k ▹ u ▹ v)
    (y := Term.leastFixedPoint ▹ (Loop.step ▹ a.k ▹ u ▹ v)) (Loop.scan_at _ _ _)

variable {r : Cell (Program (tags a)) → Cell (Program (tags a)) → Prop}

theorem invariantOn (c : Logic r) (p q : Cell U) (z s u v : U) (i : On r Y (family p q))
    (base : r p (q.pull (Loop.beginAt a z)))
    (next : r ((p.pull tl).meet q) (q.pull (Loop.forward a s)))
    (out : r ((p.pull tl).meet q) (Cell.eq (Loop.call a u) (Loop.call a v))) :
    r p (Cell.eq ((Loop.stream a).observe a z s u) ((Loop.stream a).observe a z s v)) := by
  rw [Loop.Base.observe,Loop.Base.observe,reader_eq beta]
  exact compare c i (update_eq beta s) (body_eq beta z s) base next out

theorem invariant (c : Logic r) (i : Rule r Y) : Loop.Invariant (Loop.stream a) a r :=
  fun p q z s u v => invariantOn beta c p q z s u v (i _)

end Hstar.Observation.Completion.Reflection.FixRespect
