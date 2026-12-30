module

public import Hstar.Oracle.AuditFresh
import Hstar.Oracle.AuditPrograms

/-! # Comparing Scott data by simultaneous descent

The comparator returns the identity on matching numerals and bottom
on different numerals. The conversion laws below are open equations,
so the predecessor arguments need no data assumption.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Delta
open Hstar.Algebra
section
local infixl:70 " ▹ " => Term.app
local infixl:70 " ⋆ " => Expr.app
local notation "c" => Expr.const (α := Fin 3)
local notation "x" => Expr.var (α := Fin 3) 1
local notation "y" => Expr.var (α := Fin 3) 0
local notation "f" => Expr.var (α := Fin 3) 2

/-- At zero, inspect the second input. At a successor, the composition
passes the predecessor to the recursive call before inspecting the second input. -/
def body : Expr (Fin 3) :=
  x ⋆ (y ⋆ c .identity ⋆ c .bottom) ⋆ (c .b ⋆ (y ⋆ c .bottom) ⋆ f)

def step := Expr.closeFin body.bindFin.bindFin.bindFin
def same := Term.leastFixedPoint ▹ step

/-- Compose the comparison with the one-field tuple of a selected output. -/
def select (i : Fin 3) :=
  let t := c .b ⋆ (c same ⋆ x ⋆ y) ⋆ (c .box ⋆ (f ⋆ Expr.var i))
  Expr.closeFin t.bindFin.bindFin.bindFin

def diag := select 1
def other := select 0
def strict := Term.comp (Term.b ▹ (Term.box ▹ Term.bottom)) same
def blank := Term.k ▹ (Term.k ▹ Term.bottom)

end

open Audit (act compose open_base)
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
local notation "Z" => v(Term.k)
local notation "N" => v(Term.inr)
local notation "I" => v(Term.identity)
local notation "BOT" => v(Term.bottom)
local notation "B" => v(Term.b)
local notation "CI" => v(Term.box)

theorem step_at (r x y : Audit.Open) :
    v(step) ⬝ r ⬝ x ⬝ y = x ⬝ (y ⬝ I ⬝ BOT) ⬝ (B ⬝ (y ⬝ BOT) ⬝ r) := by
  simp only [step,body,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem same_unfold : v(same) = v(step) ⬝ v(same) := Audit.unfold_fixed v(step)

theorem same_at (x y : Audit.Open) :
    v(same) ⬝ x ⬝ y = x ⬝ (y ⬝ I ⬝ BOT) ⬝ (B ⬝ (y ⬝ BOT) ⬝ v(same)) := by
  conv_lhs => rw [same_unfold,step_at]

theorem diag_at (f x y : Audit.Open) :
    v(diag) ⬝ f ⬝ x ⬝ y = B ⬝ (v(same) ⬝ x ⬝ y) ⬝ (CI ⬝ (f ⬝ x)) := by
  simp only [diag,select,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem other_at (f x y : Audit.Open) :
    v(other) ⬝ f ⬝ x ⬝ y = B ⬝ (v(same) ⬝ x ⬝ y) ⬝ (CI ⬝ (f ⬝ y)) := by
  simp only [other,select,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem strict_at (x y : Audit.Open) : v(strict) ⬝ x ⬝ y = v(same) ⬝ x ⬝ y ⬝ BOT := by
  rw [strict,compose,act,Algebra.b_apply,act,Term.box,act,Algebra.c_apply,Algebra.identity_apply]

theorem blank_at (x y : Audit.Open) : v(blank) ⬝ x ⬝ y = BOT := by
  rw [blank,act,Algebra.k_apply,act,Algebra.k_apply]

theorem same_zz : v(same) ⬝ Z ⬝ Z = I := by
  rw [same_at,Algebra.k_apply,Algebra.k_apply]

theorem same_zs (y : Audit.Open) : v(same) ⬝ Z ⬝ (N ⬝ y) = BOT := by
  rw [same_at,Algebra.k_apply,Audit.inj,open_base.bot]

theorem same_sz (x : Audit.Open) : v(same) ⬝ (N ⬝ x) ⬝ Z = BOT := by
  rw [same_at,Audit.inj,Algebra.b_apply,Algebra.k_apply]

theorem same_ss (x y : Audit.Open) : v(same) ⬝ (N ⬝ x) ⬝ (N ⬝ y) = v(same) ⬝ x ⬝ y := by
  rw [same_at,Audit.inj,Algebra.b_apply,Audit.inj]

theorem id_comp (x : Audit.Open) : B ⬝ I ⬝ x = x := by
  apply open_base.ext
  intro a
  rw [Algebra.b_apply,Algebra.identity_apply]

theorem bot_comp (x : Audit.Open) : B ⬝ BOT ⬝ x = BOT := by
  apply open_base.ext
  intro a
  rw [Algebra.b_apply,open_base.bot,open_base.bot]

theorem diag_zz (f : Audit.Open) : v(diag) ⬝ f ⬝ Z ⬝ Z = CI ⬝ (f ⬝ Z) := by
  rw [diag_at,same_zz,id_comp]

theorem diag_zs (f y : Audit.Open) : v(diag) ⬝ f ⬝ Z ⬝ (N ⬝ y) = BOT := by
  rw [diag_at,same_zs,bot_comp]

theorem diag_sz (f x : Audit.Open) : v(diag) ⬝ f ⬝ (N ⬝ x) ⬝ Z = BOT := by
  rw [diag_at,same_sz,bot_comp]

theorem diag_ss (f x y : Audit.Open) :
    v(diag) ⬝ f ⬝ (N ⬝ x) ⬝ (N ⬝ y) = v(diag) ⬝ (B ⬝ f ⬝ N) ⬝ x ⬝ y := by
  rw [diag_at,same_ss,diag_at,Algebra.b_apply]

theorem other_zz (f : Audit.Open) : v(other) ⬝ f ⬝ Z ⬝ Z = CI ⬝ (f ⬝ Z) := by
  rw [other_at,same_zz,id_comp]

theorem other_zs (f y : Audit.Open) : v(other) ⬝ f ⬝ Z ⬝ (N ⬝ y) = BOT := by
  rw [other_at,same_zs,bot_comp]

theorem other_sz (f x : Audit.Open) : v(other) ⬝ f ⬝ (N ⬝ x) ⬝ Z = BOT := by
  rw [other_at,same_sz,bot_comp]

theorem other_ss (f x y : Audit.Open) :
    v(other) ⬝ f ⬝ (N ⬝ x) ⬝ (N ⬝ y) = v(other) ⬝ (B ⬝ f ⬝ N) ⬝ x ⬝ y := by
  rw [other_at,same_ss,other_at,Algebra.b_apply]

theorem strict_zz : v(strict) ⬝ Z ⬝ Z = BOT := by
  rw [strict_at,same_zz,Algebra.identity_apply]

theorem strict_zs (y : Audit.Open) : v(strict) ⬝ Z ⬝ (N ⬝ y) = BOT := by
  rw [strict_at,same_zs,open_base.bot]

theorem strict_sz (x : Audit.Open) : v(strict) ⬝ (N ⬝ x) ⬝ Z = BOT := by
  rw [strict_at,same_sz,open_base.bot]

theorem strict_ss (x y : Audit.Open) :
    v(strict) ⬝ (N ⬝ x) ⬝ (N ⬝ y) = v(strict) ⬝ x ⬝ y := by
  rw [strict_at,same_ss,strict_at]

theorem blank_zz : v(blank) ⬝ Z ⬝ Z = BOT := blank_at _ _

theorem blank_zs (y : Audit.Open) : v(blank) ⬝ Z ⬝ (N ⬝ y) = BOT := blank_at _ _

theorem blank_sz (x : Audit.Open) : v(blank) ⬝ (N ⬝ x) ⬝ Z = BOT := blank_at _ _

theorem blank_ss (x y : Audit.Open) : v(blank) ⬝ (N ⬝ x) ⬝ (N ⬝ y) = v(blank) ⬝ x ⬝ y := by
  rw [blank_at,blank_at]

end Hstar.Observation.Completion.Reflection.Delta
