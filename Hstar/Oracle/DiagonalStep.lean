module

public import Hstar.Oracle.DiagonalTerms
import Hstar.Oracle.AuditPrograms

/-! # The simultaneous successor acts by postcomposition on observations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Delta
open Hstar.Algebra
open Audit (act compose open_base)
local infixl:70 " ▹ " => Term.app
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
local notation "I" => v(Term.identity)
local notation "CI" => v(Term.box)
local notation "B" => v(Term.b)
local notation "N" => v(Term.inr)
local notation "Z" => v(Term.k)

def post := Term.c ▹ Term.b ▹ (Term.c ▹ Term.b ▹ .inr)

/-- A row comparison checks just three boundary conditions. -/
structure Edges (f g : Term) : Prop where
  corner : v(f) ⬝ Z ⬝ Z = v(g) ⬝ Z ⬝ Z
  left : ∀ y, v(f) ⬝ Z ⬝ (N ⬝ y) = v(g) ⬝ Z ⬝ (N ⬝ y)
  right : ∀ x, v(f) ⬝ (N ⬝ x) ⬝ Z = v(g) ⬝ (N ⬝ x) ⬝ Z

def Steps (f op : Term) :=
  ∀ x y, v(f) ⬝ (N ⬝ x) ⬝ (N ⬝ y) = v(op) ⬝ (v(f) ⬝ x ⬝ y)

theorem post_at (t x : Audit.Open) :
    B ⬝ t ⬝ (CI ⬝ (N ⬝ x)) = v(post) ⬝ (B ⬝ t ⬝ (CI ⬝ x)) := by
  apply open_base.ext
  intro a
  simp only [post,Term.box,act,Algebra.b_apply,Algebra.c_apply,Algebra.identity_apply]

theorem edgesStrict : Edges strict blank where
  corner := strict_zz.trans blank_zz.symm
  left x := (strict_zs x).trans (blank_zs x).symm
  right x := (strict_sz x).trans (blank_sz x).symm

theorem stepStrict : Steps strict .identity :=
  fun x y => (strict_ss x y).trans (Algebra.identity_apply _).symm

theorem stepBlank : Steps blank .identity :=
  fun x y => (blank_ss x y).trans (Algebra.identity_apply _).symm

def lhs := diag ▹ .identity
def rhs := other ▹ .identity

theorem edgesBox : Edges lhs rhs where
  corner := (diag_zz I).trans (other_zz I).symm
  left x := (diag_zs I x).trans (other_zs I x).symm
  right x := (diag_sz I x).trans (other_sz I x).symm

theorem stepLeft : Steps lhs post := by
  intro x y
  rw [lhs,act,diag_at,diag_at,same_ss,Algebra.identity_apply,Algebra.identity_apply,post_at]

theorem stepRight : Steps rhs post := by
  intro x y
  rw [rhs,act,other_at,other_at,same_ss,Algebra.identity_apply,Algebra.identity_apply,post_at]

end Delta

end Hstar.Observation.Completion.Reflection
