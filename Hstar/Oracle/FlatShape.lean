module

public import Hstar.Oracle.SequentFrame

/-! # Erasing the formula shape from the final program
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
/-- A shape guides compilation in Lean. No label occurs in the emitted expression. -/
inductive Shape where
  | test
  | reject (a : Shape)
  | both (a b : Shape)

abbrev structureOnly : Sequent.Layout := ⟨Shape,.test,.reject,.both⟩

/-- Keep the program algebra and use pairing at every conjunction. -/
def Bare (U : Type) := U

variable {U : Type} [Frame U]

instance flat : Frame (Bare U) where
  b := basis U
  layout := structureOnly
  merge _ _ := (basis U).pr
  drop := @Frame.drop U _
  beta := @Frame.beta U _

local notation "B" => Sequent.basis U
local notation "hd" => Shallow.Basis.hd (Sequent.basis U)
local notation "tl" => Shallow.Basis.tl (Sequent.basis U)
local notation "comp" => Shallow.Basis.dot (Sequent.basis U)
local notation "Q" => Cell (Bare U)

/-- The higher-order reading is rejection even though the underlying
program for binding is the one previously used for universality. -/
def emit : Shape → U → U
  | .test, f => (B).atom (comp hd f) (comp tl f)
  | .reject a, f => (B).all (emit a ((B).sub (comp f tl) hd))
  | .both a b, f => (B).push (emit a (comp hd f)) (emit b (comp tl f))

def fields (p : Q) : U := p.body
def tree (p : Q) : Shape := p.rank

def erase (p : Q) : U := emit (tree p) (fields p)

theorem emit_pull (a : Shape) (f t : U) : comp (emit a f) t = emit a (comp f t) := by
  induction a generalizing f t with
  | test => rw [emit,emit,(B).atom_dot,(B).assoc,(B).assoc]
  | reject a ih =>
    rw [emit,emit,(B).all_dot,ih,(B).distribute,Basis.lift,(B).assoc,(B).tl_push,
      (B).hd_push,(B).assoc]
  | both a b ia ib =>
    rw [emit,emit,(B).push_dot,ia,ib,(B).assoc,(B).assoc]

theorem erase_pull (p : Q) (t : U) :
    erase (p.pull t : Q) = comp (erase p) t := (emit_pull ..).symm

theorem erase_eq (f g : U) :
    erase (Cell.eq f g : Q) = (B).atom f g := by
  change emit .test ((B).push f g) = _
  rw [emit,(B).hd_push,(B).tl_push]

theorem erase_meet (p q : Q) :
    erase (p.meet q) = (B).push (erase p) (erase q) := by
  change emit (.both (tree p) (tree q)) ((B).push (fields p) (fields q)) = _
  rw [emit,(B).hd_push,(B).tl_push]
  rfl

def negative (x : U) := (B).all (comp x tl)

theorem erase_neg (p : Q) : erase p.neg = negative (erase p) := by
  change emit (.reject (tree p)) (comp (B).k (fields p)) = _
  rw [emit,(B).assoc,Frame.drop,negative,erase,emit_pull]

theorem erase_all (p : Q) :
    erase p.all = (B).all (negative (erase p)) := by
  change emit (.reject (tree p.neg)) ((B).ap (B).unc (fields p.neg)) = _
  rw [emit,Frame.beta]
  change (B).all (emit _ (comp _ (repack U))) = _
  rw [← emit_pull]
  change (B).all (comp (erase p.neg) (repack U)) = _
  rw [erase_neg]
  have h := (B).all_dot (negative (erase p)) (B).i
  rw [(B).right,Basis.lift,(B).left] at h
  exact h.symm

end Flat

end Hstar.Observation.Completion.Reflection
