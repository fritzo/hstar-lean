module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.AuditFresh

/-! # Four equations written with the short composition and exchange combinators
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Audit.Short
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
local notation "S" => Term.s
local notation "K" => Term.k
local notation "I" => Term.identity

def blue := S ▹ (K ▹ S) ▹ K
def flip := S ▹ (blue ▹ blue ▹ S) ▹ (K ▹ K)
def dot (x y : Term) := blue ▹ x ▹ y

local notation "B" => blue
local notation "C" => flip
local infixr:60 " ◆ " => dot

def law : Fin 6 → Term × Term
  | 0 => ((B ▹ S) ◆ S ◆ (S ▹ (K ▹ S)), C ▹ (B ◆ S ◆ (B ▹ S) ◆ S) ▹ S)
  | 1 => (S ◆ (B ▹ K), K)
  | 2 => (C ▹ (B ◆ B) ▹ K, B ▹ K)
  | 3 => (C ▹ B ▹ I, I)
  | 4 => (Term.top,K ▹ Term.top)
  | 5 => (Term.bottom,K ▹ Term.bottom)

variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

theorem blue_one (f : D) : v(B) ⬝ f = v(S) ⬝ (v(K) ⬝ f) := by
  rw [blue,act,act,Algebra.s_apply,act,Algebra.k_apply]

theorem blue_at (f g x : D) : v(B) ⬝ f ⬝ g ⬝ x = f ⬝ (g ⬝ x) := by
  rw [blue_one,Algebra.s_apply,Algebra.k_apply]

theorem flip_at (f x y : D) : v(C) ⬝ f ⬝ x ⬝ y = f ⬝ y ⬝ x := by
  simp only [flip,act,Algebra.s_apply,Algebra.k_apply,blue_at]

theorem blue_eq : (Algebra.denote B : Open) = Algebra.denote Term.b := by
  apply open_base.ext
  intro f
  apply open_base.ext
  intro g
  apply open_base.ext
  intro x
  rw [blue_at,Algebra.b_apply]

theorem flip_eq : (Algebra.denote C : Open) = Algebra.denote Term.c := by
  apply open_base.ext
  intro f
  apply open_base.ext
  intro g
  apply open_base.ext
  intro x
  rw [flip_at,Algebra.c_apply]

def Valid (D : Type*) [CombinatoryAlgebra D] :=
  ∀ i, (Algebra.denote (law i).1 : D) = Algebra.denote (law i).2

variable (h : Valid D)
include h

theorem Valid.subst (f g x : D) :
    v(S) ⬝ (v(S) ⬝ (v(S) ⬝ (v(K) ⬝ v(S)) ⬝ f) ⬝ g) ⬝ x =
      v(S) ⬝ (v(S) ⬝ f ⬝ x) ⬝ (v(S) ⬝ g ⬝ x) := by
  have e := congrArg (fun z : D => z ⬝ f ⬝ g ⬝ x) (h 0)
  simpa only [law,dot,act,flip_at,blue_at,Algebra.s_apply,Algebra.k_apply] using e

theorem Valid.const (f g : D) :
    v(S) ⬝ (v(S) ⬝ (v(K) ⬝ v(K)) ⬝ f) ⬝ g = f := by
  have e := congrArg (fun z : D => z ⬝ f ⬝ g) (h 1)
  simpa only [law,dot,act,blue_at,blue_one v(K),Algebra.k_apply] using e

theorem Valid.map (f x : D) :
    v(S) ⬝ (v(K) ⬝ f) ⬝ (v(K) ⬝ x) = v(K) ⬝ (f ⬝ x) := by
  have e := congrArg (fun z : D => z ⬝ f ⬝ x) (h 2)
  simpa only [law,dot,act,flip_at,blue_at,blue_one f] using e

theorem Valid.eta (f : D) : v(S) ⬝ (v(K) ⬝ f) ⬝ v(I) = f := by
  have e := congrArg (fun z : D => z ⬝ f) (h 3)
  simpa only [law,act,flip_at,blue_one f,Algebra.identity_apply] using e

theorem Valid.top (x : D) : v(.top) ⬝ x = v(.top) :=
  (congrArg (fun z : D => z ⬝ x) (h 4)).trans (Algebra.k_apply _ _)

theorem Valid.bot (x : D) : v(.bottom) ⬝ x = v(.bottom) :=
  (congrArg (fun z : D => z ⬝ x) (h 5)).trans (Algebra.k_apply _ _)

end Audit.Short

end Hstar.Observation.Completion.Reflection
