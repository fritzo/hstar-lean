module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.AuditFresh

/-! # Six closed equations for reasoning with fresh probes

The first two equations make pointwise application into a combinatory
algebra. The third says constant functions preserve application, and
the fourth removes a fresh probe. The last two give absorption.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit.Basis
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "S" => Term.s
local notation "K" => Term.k
local notation "B" => Term.b
local notation "C" => Term.c
local notation "I" => Term.identity

/-- All six pairs are closed terms. The rule chooses a pair by index. -/
def law : Fin 6 → Term × Term
  | 0 => ((B ▹ S) ◆ S ◆ (S ▹ (K ▹ S)), C ▹ (B ◆ S ◆ (B ▹ S) ◆ S) ▹ S)
  | 1 => (S ◆ (S ▹ (K ▹ K)), K)
  | 2 => (C ▹ (B ◆ S ◆ K) ▹ K, B ▹ K)
  | 3 => (C ▹ (S ◆ K) ▹ I, I)
  | 4 => (Term.top,K ▹ Term.top)
  | 5 => (Term.bottom,K ▹ Term.bottom)

def Valid (D : Type*) [CombinatoryAlgebra D] :=
  ∀ i, (Algebra.denote (law i).1 : D) = Algebra.denote (law i).2

variable {D : Type*} [CombinatoryAlgebra D] (h : Valid D)
local notation "v(" t ")" => (Algebra.denote t : D)

theorem open_valid : Valid Open := by
  intro i
  match i with
  | 0 =>
    apply open_base.ext
    intro f
    apply open_base.ext
    intro g
    apply open_base.ext
    intro x
    apply open_base.ext
    intro t
    simp only [law,Term.comp,act,Algebra.c_apply,Algebra.b_apply,Algebra.s_apply,Algebra.k_apply]
  | 1 =>
    apply open_base.ext
    intro f
    apply open_base.ext
    intro g
    apply open_base.ext
    intro t
    simp only [law,Term.comp,act,Algebra.b_apply,Algebra.s_apply,Algebra.k_apply]
  | 2 =>
    apply open_base.ext
    intro f
    apply open_base.ext
    intro x
    apply open_base.ext
    intro t
    simp only [law,Term.comp,act,Algebra.c_apply,Algebra.b_apply,Algebra.s_apply,Algebra.k_apply]
  | 3 =>
    apply open_base.ext
    intro f
    apply open_base.ext
    intro t
    simp only [law,Term.comp,act,Algebra.c_apply,Algebra.b_apply,Algebra.s_apply,
      Algebra.k_apply,Algebra.identity_apply]
  | 4 =>
    apply open_base.ext
    intro x
    simp only [law,act,open_top,Algebra.k_apply]
  | 5 =>
    apply open_base.ext
    intro x
    simp only [law,act,open_base.bot,Algebra.k_apply]

include h

theorem Valid.subst (f g x : D) :
    v(S) ⬝ (v(S) ⬝ (v(S) ⬝ (v(K) ⬝ v(S)) ⬝ f) ⬝ g) ⬝ x =
      v(S) ⬝ (v(S) ⬝ f ⬝ x) ⬝ (v(S) ⬝ g ⬝ x) := by
  have e := congrArg (fun z : D => z ⬝ f ⬝ g ⬝ x) (h 0)
  simpa only [law,Term.comp,act,Algebra.c_apply,Algebra.b_apply,Algebra.s_apply] using e

theorem Valid.const (f g : D) : v(S) ⬝ (v(S) ⬝ (v(K) ⬝ v(K)) ⬝ f) ⬝ g = f := by
  have e := congrArg (fun z : D => z ⬝ f ⬝ g) (h 1)
  simpa only [law,Term.comp,act,Algebra.b_apply,Algebra.k_apply] using e

theorem Valid.map (f x : D) :
    v(S) ⬝ (v(K) ⬝ f) ⬝ (v(K) ⬝ x) = v(K) ⬝ (f ⬝ x) := by
  have e := congrArg (fun z : D => z ⬝ f ⬝ x) (h 2)
  simpa only [law,Term.comp,act,Algebra.c_apply,Algebra.b_apply] using e

theorem Valid.eta (f : D) : v(S) ⬝ (v(K) ⬝ f) ⬝ v(I) = f := by
  have e := congrArg (fun z : D => z ⬝ f) (h 3)
  simpa only [law,Term.comp,act,Algebra.c_apply,Algebra.b_apply,Algebra.identity_apply] using e

theorem Valid.top (x : D) : v(.top) ⬝ x = v(.top) :=
  (congrArg (fun z : D => z ⬝ x) (h 4)).trans (Algebra.k_apply _ _)

theorem Valid.bot (x : D) : v(.bottom) ⬝ x = v(.bottom) :=
  (congrArg (fun z : D => z ⬝ x) (h 5)).trans (Algebra.k_apply _ _)

end Hstar.Observation.Completion.Reflection.Audit.Basis
