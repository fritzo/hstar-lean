module

public import Hstar.Oracle.SwitchCases
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.DiagonalCode

/-! # One switch equation by simultaneous induction and diagonal replacement
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Choice
open Hstar.Algebra Sequent Loop.Callback
open Formal (pointwise first second push)
open Audit (open_base compose act shared binary pushed)
open Delta (Plain code red atPair)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
local notation "B" => Sequent.basis Plain
local notation "comp" => Shallow.Basis.dot B
local notation "seed" => Shallow.Basis.zeroT B
local notation "next" => Shallow.Basis.inr B
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "I" => Shallow.Basis.i B
local notation "K" => Shallow.Basis.k B
local notation "ap" => Shallow.Basis.ap B
local notation "sub" => Shallow.Basis.sub B
local notation "diagT" => pointwise test Term.identity
local notation "seedT" => Term.k ▹ Term.k
local notation "N" => Term.inr
local notation "reader" => Flat.callback red
local notation "D" => Cell.eq (Loop.Callback.observer reader) (Shallow.Basis.ci B)
local notation "two" => Cell.meet (Cell.pull D tl) (Cell.pull D hd)
local notation "checkT" => inspect ▹ (use ▹ arms)

theorem seed_eq : comp (sub (code test) I) seed = comp (ap K K) seed := by
  apply red.beta (x := diagT ◆ seedT) (y := seedT ◆ seedT)
  apply open_base.ext
  intro x
  simp only [compose,shared,act,Algebra.k_apply,Algebra.identity_apply,zz]

theorem next_eq : comp (sub (code test) I) next = sub (code test) I := by
  apply red.beta (x := diagT ◆ N) (y := diagT)
  apply open_base.ext
  intro x
  simp only [compose,shared,Algebra.identity_apply,ss]

section
local infixl:70 " ⋆ " => Expr.app
local notation "c" => Expr.const (α := Fin 2)
local notation "u" => Expr.var (α := Fin 2) 1
local notation "f" => Expr.var (α := Fin 2) 0

def auxBody : Expr (Fin 2) :=
  let x := c second ⋆ (c second ⋆ u)
  let y := c first ⋆ (c second ⋆ u)
  c test ⋆ x ⋆ y ⋆ (f ⋆ x) ⋆ (c first ⋆ u ⋆ (f ⋆ y) ⋆ c .bottom)

def aux := Expr.closeFin auxBody.bindFin.bindFin
end

theorem aux_at (d e f : Audit.Open) :
    let x := v(second) ⬝ e
    let y := v(first) ⬝ e
    v(aux) ⬝ (v(.pair) ⬝ d ⬝ e) ⬝ f =
      v(test) ⬝ x ⬝ y ⬝ (f ⬝ x) ⬝ (d ⬝ (f ⬝ y) ⬝ v(.bottom)) := by
  have h (z : Audit.Open) : v(aux) ⬝ z ⬝ f =
      v(test) ⬝ (v(second) ⬝ (v(second) ⬝ z)) ⬝ (v(first) ⬝ (v(second) ⬝ z)) ⬝
        (f ⬝ (v(second) ⬝ (v(second) ⬝ z))) ⬝
        (v(first) ⬝ z ⬝ (f ⬝ (v(first) ⬝ (v(second) ⬝ z))) ⬝ v(.bottom)) := by
    simp only [aux,auxBody,Audit.close,Audit.bind,Algebra.eval]
    rfl
  rw [h,Audit.fst_at,Audit.snd_at]

theorem aux_test :
    comp (code aux) ((B).plug (comp (sub (code test) I) tl)) = code checkT := by
  apply red.beta (x := aux ◆ push (diagT ◆ second) Term.identity) (y := checkT)
  apply open_base.ext
  intro x
  apply open_base.ext
  intro f
  simp only [compose,pushed,shared,Algebra.identity_apply,aux_at,act,linear,inspect_at]

theorem aux_true :
    comp (code aux) ((B).plug (comp (ap K K) tl)) = view (code left) := by
  apply red.beta (x := aux ◆ push (seedT ◆ second) Term.identity) (y := atPair left)
  apply open_base.ext
  intro x
  apply open_base.ext
  intro f
  simp only [compose,pushed,shared,Algebra.identity_apply,aux_at,act,Algebra.k_apply,atPair,left_at]

theorem right_eq : view (U := Plain) (code right) = comp (B).ci hd := by
  apply red.beta (x := atPair right) (y := Term.box ◆ first)
  apply open_base.ext
  intro x
  simp only [atPair,right,shared,compose,act,Algebra.k_apply]

variable {r : Cell Plain → Cell Plain → Prop}
  (c : Logic r) (w : Loop.Compares r (Flat.callback red).tape)
include c w

theorem diagonal : r D (Cell.eq (sub (code test) I) (ap K K)) := by
  apply (reader).single c w
  · rw [seed_eq]
    exact c.identity _ _
  rw [next_eq,(B).constant]
  exact c.right _ _

theorem inspect_eq : r two (Cell.eq (code checkT) (comp (B).ci hd)) := by
  have a := c.pull (diagonal c w) tl
  rw [Cell.eq_pull (sub (code test) I)] at a
  let q := Cell.eq (U := Plain) (code aux) (comp (comp (B).ci hd) tl)
  have b (z : Plain) : q.pull ((B).plug z) =
      Cell.eq (comp (code aux) ((B).plug z)) (comp (B).ci hd) := by
    unfold q
    erw [Cell.eq_pull (U := Plain) _ _,(B).assoc _ tl,Shallow.Basis.plug,(B).tl_push,(B).right]
  rw [← aux_test,← b]
  apply c.replaceIn (c.trans (c.left _ _) a)
  rw [b,aux_true,← right_eq]
  exact Delta.compare c w edges step_left step_right

end Choice

end Hstar.Observation.Completion.Reflection
