module

public import Hstar.Oracle.ScottCases
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Exact decoding on an orbit from two equations
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "R" => embed (Algebra.denote Term.inr)

structure OrbitSplit (z s k : Completion) : Prop where
  seed : app k z = K
  next : app (guard (orbit z s)) (comp k s) = app (guard (orbit z s)) R

namespace OrbitSplit
variable {z s k : Completion}

private theorem selectRun (z s p f : Completion) :
    app (select (orbit z s) p) f = ⨆ n, app (app p (run z s n)) (app f (run z s n)) := by
  simp only [select,tran_apply,guard_apply,orbit_at,subs_apply]

private theorem splitSup (f : ℕ → Completion) :
    (⨆ n, f n) = f 0 ⊔ ⨆ n, f (n+1) := by
  refine le_antisymm (iSup_le ?_) (sup_le (le_iSup _ 0) (iSup_le fun n => le_iSup _ (n+1)))
  rintro (_|n)
  · exact le_sup_left
  exact (le_iSup (fun i => f (i+1)) n).trans le_sup_right

private theorem right_at (x p q : Completion) :
    app (Trees.casesOf p q) (app R x) = app q x := by
  rw [Trees.casesOf,comp_apply,box_at,box_at]
  approximate_completion
  exact Behavior.inr_apply _ _ _

variable (h : OrbitSplit z s k)
include h

/-- Slide the two handlers into the guard callback. This is an
aggregate calculation with no prior assumption of point separation. -/
theorem selectInspect (p q f : Completion) :
    app (select (orbit z s) (Splits.inspect k p q)) f =
      app p (app f z) ⊔ app (select (orbit z s) q) (comp f s) := by
  rw [selectRun,splitSup,run,Splits.inspect,comp_apply,h.seed]
  have base : app (Trees.casesOf p q) K = p := by
    rw [Trees.casesOf,comp_apply,box_at,box_at,k_apply]
  rw [base,selectRun]
  congr 1
  have e := congrArg (fun u => app u (comp (app C (Trees.casesOf p q)) (comp f s))) h.next
  simp only [guard_apply,orbit_at,subs_apply,comp_apply,tran_apply,right_at] at e
  simp only [run,comp_apply]
  exact e

theorem probeBox (n : ℕ) :
    select (orbit z s) (Splits.probe k n) = app box (run z s n) := by
  induction n with
  | zero =>
    apply ext_app
    intro f
    rw [Splits.probe,h.selectInspect,run,box_at,identity_apply,selectRun]
    exact sup_eq_left.mpr (iSup_le fun i => by rw [bot_apply,bot_apply]; exact embed_bot_le _)
  | succ n ih =>
    apply ext_app
    intro f
    rw [Splits.probe,h.selectInspect,bot_apply,ih,box_at,box_at,comp_apply,run]
    exact sup_eq_right.mpr (embed_bot_le _)

theorem selectable : Selectable (fun x => ∃ n, run z s n = x) := by
  apply (selectable_iff (orbit_enumerates z s)).mpr
  rintro _ ⟨n,rfl⟩
  exact ⟨_,h.probeBox n⟩

theorem atNext (n : ℕ) : app k (app s (run z s n)) = app R (run z s n) := by
  rw [← comp_apply]
  have eq := guard_exact (orbit_enumerates z s) h.selectable
  exact le_antisymm ((eq _ _).mp h.next.le _ ⟨n,rfl⟩) ((eq _ _).mp h.next.ge _ ⟨n,rfl⟩)

omit h in
theorem iff_points :
    OrbitSplit z s k ↔ app k z = K ∧ ∀ n, app k (app s (run z s n)) = app R (run z s n) := by
  refine ⟨fun a => ⟨a.seed,a.atNext⟩,fun ⟨a,b⟩ => ⟨a,?_⟩⟩
  apply ext_app
  intro p
  simp only [guard_apply,orbit_at,subs_apply,comp_apply,b]

end OrbitSplit
end Hstar.Observation.Completion.Shallow
