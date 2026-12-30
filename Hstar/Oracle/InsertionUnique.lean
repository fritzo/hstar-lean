module

public import Hstar.Oracle.InsertionEquality
public import Hstar.Oracle.EnumRecursion
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # The equality program is uniquely determined on its first argument
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open DataPrograms
local notation "C" => embed (Algebra.denote Term.c)
variable {α : Type} {A : DataPrograms α}

theorem scan_mono {p q : Completion} (x : A.Nodes)
    (h : ∀ i, Child x i → app p i.val ≤ app q i.val) :
    app (app scan p) x.val ≤ app (app scan q) x.val := by
  induction x using Insertion.induction with
  | e i => rw [scan_empty,scan_empty]
  | a x y _ ih =>
    rw [scan_add,scan_add]
    exact sup_le_sup (h x ((child_add _ _ _).mpr (.inl rfl)))
      (ih fun z e => h z ((child_add _ _ _).mpr (.inr e)))

theorem every_mono {p q : Completion} (x : A.Nodes)
    (h : ∀ i, Child x i → app p i.val ≤ app q i.val) :
    app (app every p) x.val ≤ app (app every q) x.val := by
  induction x using Insertion.induction with
  | e i => rw [every_empty,every_empty]
  | a x y _ ih =>
    rw [every_add,every_add]
    exact app_mono (h x ((child_add _ _ _).mpr (.inl rfl)))
      (ih fun z e => h z ((child_add _ _ _).mpr (.inr e)))

theorem depends_compare (A : DataPrograms α) : A.trees.Depends Child compareStep := by
  intro p q x h
  apply le_of_app_le
  intro y
  change app (app (app compareStep p) x.val) y ≤ app (app (app compareStep q) x.val) y
  rw [compare_at,compare_at,subset_at,subset_at,subset_at,subset_at]
  apply app_mono
  · apply every_mono
    intro i hi
    rw [tran_apply,tran_apply,comp_apply,comp_apply]
    exact app_mono (app_mono le_rfl (h _ hi)) le_rfl
  refine app_mono (app_mono le_rfl (le_of_app_le ?_)) le_rfl
  intro j
  rw [tran_apply,tran_apply,comp_apply,comp_apply]
  apply scan_mono
  intro i hi
  rw [tran_apply,tran_apply]
  exact app_mono (h _ hi) le_rfl

theorem child_wf (A : DataPrograms α) : WellFounded (fun y x : A.Nodes => Child x y) :=
  ⟨induction_members Acc.intro⟩

theorem compare_seeded (A : DataPrograms α) : Seeded (comp A.trees.restrict compareStep) :=
  (depends_compare A).seeded (child_wf A)

theorem compare_unique (A : DataPrograms α) {r : Completion}
    (h : ∀ x : A.Nodes, app (app compareStep r) x.val = app r x.val) (x : A.Nodes) :
    app r x.val = app equal x.val := by
  have e : app A.trees.restrict (app compareStep r) = app A.trees.restrict r :=
    le_antisymm ((A.trees.restrict_order _ _).mpr fun i => (h i).le)
      ((A.trees.restrict_order _ _).mpr fun i => (h i).ge)
  have k := congrArg (fun f => app f (A.trees.point x))
    ((depends_compare A).solve (child_wf A) e)
  simp only [restrict_at] at k
  exact k

theorem member_clean (A : DataPrograms α) : A.trees.Clean (edge A) :=
  (A.trees.clean_iff _).mpr fun i j => (edges A i j _).mpr fun _ => rfl

theorem member_seeded (A : DataPrograms α) (f : Completion) :
    Seeded (DataEnum.body A.trees.enum (edge A) f) :=
  DataEnum.seeded ⟨_,A.trees,rfl⟩ (member_clean A)
    (A.trees.rows_seeded (edge A) (child_wf A)).unique f

end Hstar.Observation.Completion.Insertion
