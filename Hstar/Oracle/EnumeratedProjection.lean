module

public import Hstar.Oracle.PredicateSpace
public import Hstar.Oracle.TablePrograms
import Hstar.Oracle.KernelPower
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A predicate projection from two data programs

An enumerator runs a callback on every datum. A single equality
semipredicate selects the desired point. The projection is a finite
expression in these two programs, including for branching data.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation Reflection
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)

variable {α : Type}

structure DataPrograms (α : Type) where
  point : α → Completion
  enum : Completion
  test : Completion
  enumerate : ∀ p, app enum p = ⨆ i, app p (point i)
  same : ∀ i, app (app test (point i)) (point i) = I
  diff : ∀ i j, i ≠ j → app (app test (point i)) (point j) = BOT

namespace DataPrograms

variable (A : DataPrograms α)

theorem injective : Function.Injective A.point := by
  intro i j eq
  by_contra ne
  have bad := A.diff i j ne
  rw [← eq,A.same] at bad
  exact Plotkin.idB_ne_bot (embedding.injective bad)

theorem enumerates : Enumerates (Set.range A.point) A.enum := by
  intro p
  rw [A.enumerate]
  refine le_antisymm (iSup_le fun i => le_iSup_of_le ⟨_,i,rfl⟩ le_rfl) ?_
  apply iSup_le
  rintro ⟨_,i,rfl⟩
  exact le_iSup (fun a => app p (A.point a)) i

theorem selectable : Selectable (Set.range A.point) := by
  rintro _ ⟨i,rfl⟩
  refine ⟨_,A.same i,?_⟩
  rintro _ ⟨j,rfl⟩ ne
  exact A.diff i j fun e => ne (congrArg A.point e.symm)

theorem realize (X : Set α) : ∃ p, zerosOn A.point p = X := by
  obtain ⟨p,hp⟩ := hasKernels_iff.mpr A.selectable.isolated (A.point '' X)
  refine ⟨p,Set.ext fun i => ?_⟩
  refine (hp _ ⟨i,rfl⟩).trans ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨j,hj,e⟩
  rwa [← A.injective e]

def restrict := comp (Orbit.shift A.test) (guard A.enum)

theorem restrict_at (p : Completion) (i : α) :
    app (app A.restrict p) (A.point i) = app p (A.point i) := by
  rw [restrict,comp_apply,Orbit.shift_at,guard_apply,A.enumerate]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · rw [subs_apply]
    by_cases e : i = j
    · rw [e,A.same,identity_apply]
    rw [A.diff _ _ e,bot_apply]
    exact embed_bot_le _
  rw [subs_apply,A.same,identity_apply]

theorem restrict_order (p q : Completion) :
    app A.restrict p ≤ app A.restrict q ↔ ∀ i, app p (A.point i) ≤ app q (A.point i) := by
  constructor
  · intro h i
    simpa only [restrict_at] using app_mono h (le_refl (A.point i))
  intro h
  rw [restrict,comp_apply,comp_apply]
  apply app_mono le_rfl
  apply (guard_exact A.enumerates A.selectable p q).mpr
  rintro _ ⟨i,rfl⟩
  exact h i

def project := comp A.restrict (app B DIV)

theorem project_at (p : Completion) : app A.project p = app A.restrict (comp DIV p) := by
  rw [project,comp_apply]
  rfl

theorem project_point (p : Completion) (i : α) :
    app (app A.project p) (A.point i) = app DIV (app p (A.point i)) := by
  rw [project_at,restrict_at,comp_apply]

theorem normalizes : Normalizes A.point A.project := by
  constructor
  · intro p
    ext i
    change app (app A.project p) (A.point i) = BOT ↔ _
    rw [project_point, Kernel.normalize_zero]
    rfl
  intro p q
  rw [project_at,project_at,restrict_order]
  simp only [comp_apply, Kernel.implies, Kernel.normalize_zero]
  exact ⟨fun h _ => h _,fun h _ e => h e⟩

def space : PredicateSpace α := ⟨A.point,A.project,A.normalizes,A.realize⟩

theorem project_mem {M : Completion → Prop} (m : ClosedPrograms M) (he : M A.enum) (ht : M A.test) :
    M A.project :=
  m.compose (m.compose (m.shift ht) (m.ap (m.finite _) he)) (m.ap (m.finite _) (m.finite _))

end DataPrograms
end Hstar.Observation.Completion
