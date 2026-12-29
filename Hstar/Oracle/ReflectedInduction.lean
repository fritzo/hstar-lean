module

public import Hstar.Oracle.LocalReflection
public import Hstar.Oracle.FusedQuantifier
public import Hstar.Oracle.InductiveReflection
import Hstar.Oracle.QueryPrograms
import Hstar.Oracle.CompletedOrder

/-! # Least solutions of comparisons from rank-one witnesses

The unknown ranges over normalized zero sets. A satisfiable comparison
is closed under nonempty intersections. Its least solution has a
rank-one certificate, even when several clauses share a conclusion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open Reflection
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

variable {M : Completion → Prop} {a b f : Completion}

theorem project_mem (m : ClosedPrograms M) : M project :=
  m.compose (m.finite _) (m.ap (m.finite _) (m.finite _))

theorem step_mem (m : ClosedPrograms M) (mf : M f) : M (step f) :=
  m.compose (project_mem m) (m.compose mf (project_mem m))

def solutions (a b : Completion) : Set (Set ℕ) :=
  {X | app a (reprSet X) ≤ app b (reprSet X)}

theorem least_solution (h : (solutions a b).Nonempty) :
    ∃ X, IsLeast (solutions a b) X := by
  have cmp : ComparableFamily (solutions a b) := ⟨a,b,fun _ => Iff.rfl⟩
  let _ : Nonempty (solutions a b) := h.to_subtype
  refine ⟨⋂ i : solutions a b, i.val,cmp.intersections _ (fun i => i.property),?_⟩
  exact fun x hx => Set.iInter_subset (fun i : solutions a b => i.val) ⟨x,hx⟩

def inclusion (x y : Completion) := Query.eq (x ⊔ y) y

theorem inclusion_at (x y e : Completion) :
    (inclusion x y).Accepts e ↔ app x e ≤ app y e := by
  rw [inclusion, Query.eq_at, sup_app, sup_eq_right]

theorem inclusion_mem (m : ClosedPrograms M) (ma : M a) (mb : M b) :
    M (inclusion a b).body := m.push (m.join ma mb) mb

def solutionCheck (a b : Completion) := inclusion (comp a project) (comp b project)

theorem solutionCheck_at (a b e : Completion) :
    (solutionCheck a b).Accepts e ↔ extent e ∈ solutions a b := by
  rw [solutionCheck, inclusion_at, comp_apply, comp_apply, ← repr_extent]
  rfl

def minimumCheck (a b : Completion) :=
  let p := solutionCheck a b
  p.meet ((p.pull hd).imp (inclusion (comp project hd) (comp project tl))).fused

theorem minimumCheck_rank (a b : Completion) : (minimumCheck a b).rank = 1 := rfl

theorem minimumCheck_at (a b e : Completion) :
    (minimumCheck a b).Accepts e ↔ IsLeast (solutions a b) (extent e) := by
  simp only [minimumCheck, Query.meet_at, Query.fused_at, Query.imp_at, Query.pull_at,
    hd_pair, solutionCheck_at, inclusion_at, comp_apply, tl_pair, project_order]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h X hx
    simpa only [extent_repr] using h (reprSet X) (by rwa [extent_repr])
  exact fun h _ hx => h hx

theorem minimumCheck_mem (m : ClosedPrograms M) (ma : M a) (mb : M b) :
    M (minimumCheck a b).body := by
  have mp : M (solutionCheck a b).body :=
    inclusion_mem m (m.compose ma (project_mem m)) (m.compose mb (project_mem m))
  exact m.meet_mem mp (Query.fused_mem m (m.imp_mem (m.pull_mem mp m.hd)
    (inclusion_mem m (m.compose (project_mem m) m.hd) (m.compose (project_mem m) m.tl))))

theorem reflected_minimum (m : ClosedPrograms M) (r : ReflectsAt M 1)
    (ma : M a) (mb : M b) (h : (solutions a b).Nonempty) :
    ∃ X, IsLeast (solutions a b) X ∧ M (reprSet X) := by
  obtain ⟨X,hX⟩ := least_solution h
  have he : (minimumCheck a b).Accepts (reprSet X) :=
    (minimumCheck_at _ _ _).mpr (by rwa [extent_repr])
  obtain ⟨p,mp,hp⟩ := r _ (minimumCheck_mem m ma mb) ⟨_,he⟩
  exact ⟨extent p,(minimumCheck_at _ _ _).mp hp,by rw [repr_extent]; exact m.ap (project_mem m) mp⟩

theorem reflected_lfp (m : ClosedPrograms M) (r : ReflectsAt M 1) (mf : M f) :
    M (reprSet (operator f).lfp) := by
  have eq (X : Set ℕ) : X ∈ solutions project (step f) ↔ operator f X ⊆ X := by
    change app project (reprSet X) ≤ app (step f) (reprSet X) ↔ _
    rw [closed_iff, extent_repr]
  have h : IsLeast (solutions project (step f)) (operator f).lfp :=
    ⟨(eq _).mpr (operator f).map_lfp.le,fun _ hx => (operator f).lfp_le ((eq _).mp hx)⟩
  obtain ⟨X,hX,mX⟩ := reflected_minimum m r (project_mem m) (step_mem m mf) ⟨_,h.1⟩
  rwa [h.unique hX]

end Hstar.Observation.Completion.Kernel
