module

public import Hstar.Oracle.TreePrograms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Disjoint alternatives and unary iteration as data presentations

The same two programs are closed under sums. A seed and step with
the two case equations provide a presentation of their orbit.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
open Generation Generation.Trees Reflection Shallow
local notation "I" => embed (Algebra.denote Term.identity)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "BOT" => embed (⊥ : Behavior)

variable {α β : Type} {M : Completion → Prop}

theorem cases_right (p q x : Completion) : app (casesOf p q) (app R x) = app q x := by
  rw [casesOf,comp_apply,box_at,box_at]
  approximate_completion
  exact Behavior.inr_apply _ _ _

def sumTest (a b : Completion) := casesOf (comp leftCase a) (comp (app dispatch BOT) b)

theorem sumTest_left (a b x : Completion) :
    app (sumTest a b) (app leaf x) = casesOf (app a x) BOT := by
  rw [sumTest,cases_leaf,comp_apply,leftCase,tran_apply,dispatch_at]

theorem sumTest_right (a b x : Completion) :
    app (sumTest a b) (app R x) = casesOf BOT (app b x) := by
  rw [sumTest,cases_right,comp_apply,dispatch_at]

def sum (A : DataPrograms α) (D : DataPrograms β) : DataPrograms (α ⊕ β) where
  point := Sum.elim (fun i => app leaf (A.point i)) (fun j => app R (D.point j))
  enum := comp A.enum (Orbit.shift leaf) ⊔ comp D.enum (Orbit.shift R)
  test := sumTest A.test D.test
  enumerate p := by
    rw [sup_app,comp_apply,comp_apply,A.enumerate,D.enumerate]
    simp only [Orbit.shift_at]
    apply le_antisymm
    · exact sup_le (iSup_le fun i => le_iSup_of_le (.inl i) le_rfl)
        (iSup_le fun j => le_iSup_of_le (.inr j) le_rfl)
    apply iSup_le
    rintro (i|j)
    · exact le_sup_of_le_left (le_iSup_of_le i le_rfl)
    exact le_sup_of_le_right (le_iSup_of_le j le_rfl)
  same i := by
    cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,sumTest_left,sumTest_right,
      cases_leaf,cases_right,A.same,D.same]
  diff i j h := by
    cases i <;> cases j <;>
      simp only [Sum.elim_inl,Sum.elim_inr,sumTest_left,sumTest_right,cases_leaf,cases_right,bot_apply]
    · exact A.diff _ _ (fun e => h (congrArg Sum.inl e))
    exact D.diff _ _ (fun e => h (congrArg Sum.inr e))

theorem cases_mem (m : ClosedPrograms M) {p q : Completion} (hp : M p) (hq : M q) :
    M (casesOf p q) := m.compose (m.ap m.boxed hq) (m.ap m.boxed hp)

theorem Inside.sum {A : DataPrograms α} {D : DataPrograms β}
    (ha : A.Inside M) (hb : D.Inside M) (m : ClosedPrograms M) : (A.sum D).Inside M := by
  have l : M leftCase := m.ap (m.ap (m.finite _) (m.finite _)) (m.finite _)
  exact ⟨m.join (m.compose ha.enum (m.shift (m.finite _)))
    (m.compose hb.enum (m.shift (m.finite _))),cases_mem m (m.compose l ha.test)
      (m.compose (m.ap (m.finite _) (m.finite _)) hb.test)⟩

variable {z s k : Completion}

def iterates (h : Splits z s k) : DataPrograms ℕ where
  point := run z s
  enum := orbit z s
  test := equalityTest k
  enumerate := orbit_at
  same i := by rw [equalityTest_at h,h.probe_run,ite_eq_left rfl]
  diff i j ne := by rw [equalityTest_at h,h.probe_run,ite_eq_right ne]

theorem iterates_mem (h : Splits z s k) (m : ClosedPrograms M) (hz : M z) (hs : M s) (hk : M k) :
    (iterates h).Inside M := ⟨m.enumeration hz hs,m.test hk⟩

end Hstar.Observation.Completion.DataPrograms
