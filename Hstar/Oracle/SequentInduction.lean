module

public import Hstar.Oracle.SequentTranslation

/-! # One graph comparison yields all zero-set inductions
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "comp" => (Basis.dot B)
local notation "unit" => trivialQ U
local notation "pack" => repack U
local notation "Q" => Cell U

def inductionQuery (d : Q) (q : Q) :=
  arrow (q.pull (start U)) (arrow (bound d (arrow q (q.pull (advance U)))) (bound d q))

theorem zeros_pull (x p t : U) :
    (zeros x p).pull t = zeros (comp x t) (comp p t) := by
  simp only [zeros,Cell.eq_pull,(B).distribute,(B).constant]

theorem test_start (p : U) :
    (test p).pull (start U) = zeros (B).zeroT p := by
  change (zeros hd (comp p tl)).pull ((B).push (B).zeroT I) = _
  rw [zeros_pull,(B).hd_push,(B).assoc,(B).tl_push,(B).right]

theorem test_advance (p : U) :
    (test p).pull (advance U) = zeros (comp (B).inr hd) (comp p tl) := by
  rw [test,advance,zeros_pull,(B).hd_push,(B).assoc,(B).tl_push]

theorem test_pack (p : U) : (test p).pull pack = test p := by
  rw [test,repack,zeros_pull,(B).hd_push,(B).assoc,(B).tl_push]

theorem test_lift (p f : U) :
    (test p).pull ((B).lift f) = test (comp p f) := by
  change (zeros hd (comp p tl)).pull ((B).push hd (comp f tl)) = _
  rw [zeros_pull,(B).hd_push,(B).assoc,(B).tl_push,← (B).assoc]
  rfl

theorem advance_lift (f : U) :
    comp (advance U) ((B).lift f) = comp ((B).lift f) (advance U) := by
  change comp (advance U) ((B).push hd (comp f tl)) =
    comp ((B).push hd (comp f tl)) (advance U)
  simp only [advance,(B).push_dot,(B).assoc,(B).hd_push,(B).tl_push]

theorem start_lift (f : U) :
    comp (start U) f = comp ((B).lift f) (start U) := by
  change comp ((B).push (B).zeroT I) f =
    comp ((B).push hd (comp f tl)) ((B).push (B).zeroT I)
  rw [(B).push_dot,(B).push_dot,(B).assoc,(B).hd_push,(B).tl_push,(B).left,(B).right,
    show comp (B).zeroT f = (B).zeroT from (B).zeroT_dot _]

theorem induction_pull (d : Q) (q : Q) (f : U) :
    (inductionQuery d q).pull f = inductionQuery d (q.pull ((B).lift f)) := by
  simp only [inductionQuery,arrow_pull,bound_pull,Cell.pull_pull,start_lift,advance_lift]

theorem induction_eq (d : Q) (p : U) :
    (language d).inductOn p = inductionQuery d (test p) := by
  rw [Language.inductOn,mem_eq,mem_eq,mem_eq,inductionQuery,test_start,test_advance]
  rfl

variable {d : Cell U} {r : Cell U → Cell U → Prop}

theorem previous_advance (h : Recursion B) :
    (test h.prev).pull (advance U) = test I := by
  rw [test_advance,test,zeros,zeros,h.previous]

theorem Logic.zeroInduction (c : Logic r) (h : Recursion B)
    (cases : Cases r d) (tot : Total r d h.prev) :
    r unit (inductionQuery d (test I)) := by
  let a := (test I).pull (start U)
  let b := arrow (test I) ((test I).pull (advance U))
  let p := ((unit).meet a).meet (bound d b)
  apply c.introArrow
  apply c.introArrow
  apply c.trans _ tot
  apply cases p (arrow (test h.prev) (test I))
  · rw [arrow_pull]
    exact c.introArrow (c.trans (c.left _ _) (c.trans (c.left _ _) (c.right _ _)))
  rw [arrow_pull,previous_advance h]
  have t : r p (bound d b) := c.right _ _
  have e := (c.limit _ _ _).mp t
  unfold b at e
  rw [arrow_pull,test_pack,Cell.pull_pull,
    show comp (advance U) pack = advance U from by
      rw [advance,repack,(B).push_dot,(B).assoc,(B).hd_push,(B).tl_push]] at e
  exact c.trans (c.pair (c.right _ _) (c.left _ _)) e

theorem Logic.inducts (c : Logic r) (h : Recursion B) (cases : Cases r d)
    (tot : Total r d h.prev) : Inducts r d := by
  intro p
  have e := c.pull (c.zeroInduction h cases tot) p
  rw [unit_pull,induction_pull,test_lift,(B).left] at e
  rwa [induction_eq]

end Hstar.Observation.Completion.Reflection.Sequent
