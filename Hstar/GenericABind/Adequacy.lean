module

public import Hstar.GenericABind.Contexts
public import Hstar.Head.Exposure
public import Hstar.GenericABind.Pure

/-! The two directions for a single binder give a single-binder
convergence theorem. Substitution throughout SKJA requires a comparison
on mixed extended arguments, or a separate compositionality theorem. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code Behavior)
open Observation.Behavior

/-- A as a callback binder, with function, retraction, section in scope. -/
def genericA : Expr 0 :=
  .lam (.bind (.app (.app (.var 2) (.var 1)) (.var 0)))

private def embedContext : Observation.Context → Context 0 0
  | .hole => .hole
  | .appLeft c x => .appLeft (embedContext c) (.code x)
  | .appRight f c => .appRight (.code f) (embedContext c)

private theorem embedContext_projects (c : Observation.Context) (t : Code) :
    Projects ((embedContext c).fill (.code t)) (c.fill t) := by
  induction c with
  | hole => exact .code _
  | appLeft _ _ ih => exact .app ih (.code _)
  | appRight _ _ ih => exact .app (.code _) ih

theorem code_order_reflects {m n : Code} (h : Less (n := 0) (.code m) (.code n)) : Observation.Less m n := by
  intro c hc
  have hm := (embedContext_projects c m).converges_iff ((embedContext c).fill (.code m)).nameBound
  have hn := (embedContext_projects c n).converges_iff ((embedContext c).fill (.code n)).nameBound
  exact hn.mp (h (embedContext c) (hm.mpr hc))

def CallbackConverges (f : Term) (xs : List Term) : Prop :=
  ∃ last h, Exposes 1
    (.app (.app (.code (.ofTerm f)) (.atom (.retract 0))) (.atom (.sec 0)))
    (xs.map (fun x => .code (.ofTerm x))) last h

def Dominance : Prop := ∀ (f : Term) (xs : List Term) (r s : Behavior),
  Algebra.Admissible r s →
  applyList (app (app (Algebra.denote f) r) s) (xs.map Algebra.denote) ≠ ⊥ →
  CallbackConverges f xs

def Approximation : Prop := ∀ (f : Term) (xs : List Term),
  CallbackConverges f xs →
  ∃ r s : Behavior, Algebra.Admissible r s ∧
    applyList (app (app (Algebra.denote f) r) s) (xs.map Algebra.denote) ≠ ⊥

/-- The free occurrence of A in an SKJA program is an atom. Code leaves
also admit the repository's finite instrumentation and SKJ abbreviations. -/
inductive SKJA where
  | code (c : Code)
  | a
  | app (f x : SKJA) : SKJA

def SKJA.insert (a : Expr 0) : SKJA → Expr 0
  | .code c => .code c
  | .a => a
  | .app f x => .app (f.insert a) (x.insert a)

def SKJA.compile (a : Code) : SKJA → Code
  | .code c => c
  | .a => a
  | .app f x => .app (f.compile a) (x.compile a)

theorem SKJA.projects (a : Code) (m : SKJA) : Projects (m.insert (.code a)) (m.compile a) := by
  induction m with
  | code | a => exact .code _
  | app _ _ hf hx => exact .app hf hx

theorem SKJA.insert_mono {x y : Expr 0} (h : Less x y) (m : SKJA) :
    Less (m.insert x) (m.insert y) := by
  induction m with
  | code => exact .refl _
  | a => exact h
  | app _ _ hf hx => exact hf.app hx

theorem SKJA.insert_generic_closed (m : SKJA) : (m.insert genericA).nameBound = 0 := by
  induction m with
  | code => rfl
  | a => rfl
  | app _ _ hf hx => simp only [SKJA.insert, Expr.nameBound, hf, hx, Nat.max_self]

end Hstar.GenericABind
