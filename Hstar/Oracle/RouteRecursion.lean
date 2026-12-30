module

public import Hstar.Oracle.UniqueRows
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Localizing arbitrary recursion bodies
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation
local notation "S" => embed (Algebra.denote Term.s)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)

variable {α : Type} {A : DataPrograms α} {e f : Completion}

/-- Route recursive calls at i through the gates in row i. -/
def route (e f : Completion) :=
  comp (app (app C S) I) (comp (app B f) (app C (comp S e)))

theorem route_at (e f p i : Completion) :
    app (app (route e f) p) i = app (app f (app (app S (app e i)) p)) i := by
  rw [route,comp_apply,comp_apply,tran_apply,subs_apply,identity_apply]
  change app (app (comp f (app (app C (comp S e)) p)) i) i = _
  rw [comp_apply,tran_apply,comp_apply]

/-- The body reads its argument only at data points, including for outputs off the domain. -/
def ReadsData (A : DataPrograms α) (f : Completion) :=
  ∀ x y, (∀ j, app x (A.point j) ≤ app y (A.point j)) → app f x ≤ app f y

theorem readsData_iff : A.ReadsData f ↔ comp f A.restrict = f := by
  constructor
  · intro h
    exact ext_app fun p => (comp_apply _ _ _).trans (le_antisymm
      (h _ _ fun _ => (A.restrict_at _ _).le) (h _ _ fun _ => (A.restrict_at _ _).ge))
  intro h x y k
  conv_lhs => rw [← h,comp_apply]
  conv_rhs => rw [← h,comp_apply]
  exact app_mono le_rfl ((A.restrict_order _ _).mpr k)

theorem ReadsData.depends (d : A.ReadsData f) (e : Completion) :
    A.Depends (A.link e) (route e f) := by
  intro x y i h
  rw [route_at,route_at]
  refine app_mono (d _ _ fun j => ?_) le_rfl
  rw [subs_apply,subs_apply]
  by_cases k : A.link e i j
  · exact app_mono le_rfl (h _ k)
  change app (A.gate e i j) _ ≤ app (A.gate e i j) _
  rw [not_ne_iff.mp k,bot_apply,bot_apply]

theorem ReadsData.route (d : A.ReadsData f) (e : Completion) : A.ReadsData (route e f) := by
  intro x y h
  apply le_of_app_le
  intro i
  rw [route_at,route_at]
  exact app_mono (d _ _ fun j => by
    rw [subs_apply,subs_apply]
    exact app_mono le_rfl (h j)) le_rfl

theorem ReadsData.seeded (d : A.ReadsData f) (s : A.Clean e) (u : UniqueFix (A.rows e)) :
    Seeded (DataPrograms.route e f) := by
  intro x y hx hy
  have k := (d.depends e).compare ((A.rows_iff e s).mp u)
    (app_mono (le_refl A.restrict) hx) (app_mono le_rfl hy)
  exact hx.trans (sup_le le_rfl (((d.route e) _ _ ((A.restrict_order _ _).mp k)).trans hy))

theorem route_enum (A : DataPrograms α) (e : Completion) :
    route e (comp K A.enum) = A.rows e := by
  apply ext_app
  intro p
  apply ext_app
  intro i
  rw [route_at,comp_apply,k_apply,rows_at,A.enumerate]
  simp only [subs_apply]

theorem rows_universal (s : A.Clean e) :
    UniqueFix (A.rows e) ↔ ∀ f, A.ReadsData f → Seeded (route e f) := by
  refine ⟨fun u _ d => d.seeded s u,fun h => ?_⟩
  rw [← route_enum]
  apply Seeded.unique
  apply h
  intro x y k
  rw [comp_apply,comp_apply,A.enumerate,A.enumerate]
  exact app_mono le_rfl (iSup_mono k)

theorem guard_reads (A : DataPrograms α) (f : Completion) :
    A.ReadsData (comp f (guard A.enum)) := by
  intro x y k
  rw [comp_apply,comp_apply]
  refine app_mono le_rfl ((guard_exact A.enumerates A.selectable _ _).mpr ?_)
  rintro _ ⟨j,rfl⟩
  exact k j

end Hstar.Observation.Completion.DataPrograms
