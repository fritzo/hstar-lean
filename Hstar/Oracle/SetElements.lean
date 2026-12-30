module

public import Hstar.Oracle.InsertionPrograms
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Member enumeration turns inclusion into program order
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation DataPrograms
local notation "C" => embed (Algebra.denote Term.c)
variable {α : Type} {A : DataPrograms α}

theorem scan_le (p b : Completion) (x : A.Nodes) :
    app (app scan p) x.val ≤ b ↔ ∀ i, Child x i → app p i.val ≤ b := by
  induction x using Insertion.induction with
  | e i =>
    rw [scan_empty]
    simp [child_empty,embed_bot_le]
  | a x y _ ih =>
    rw [scan_add,sup_le_iff,ih]
    simp [child_add,or_imp,forall_and]

theorem point_le (x : Universe A) (p b : Completion) :
    app ((sets A).point x) p ≤ b ↔ ∀ i : A.Nodes, obj i = x → app p i.val ≤ b := by
  change app (A.trees.fiber obj x) p ≤ b ↔ _
  rw [fiber_at,iSup_le_iff]
  exact ⟨fun h i e => h ⟨i,e⟩,fun h i => h i.val i.property⟩

theorem point_const (x : Universe A) {p b : Completion}
    (h : ∀ i : A.Nodes, obj i = x → app p i.val = b) : app ((sets A).point x) p = b := by
  apply le_antisymm ((point_le _ _ _).mpr fun i hi => (h i hi).le)
  obtain ⟨i,hi⟩ := onto A x
  exact (h i hi).ge.trans ((point_le x p _).mp le_rfl i hi)

def out (A : DataPrograms α) := Orbit.shift (comp scan (Orbit.shift (present A)))

def elements (x : Universe A) := app (out A) ((sets A).point x)

theorem elements_le (x : Universe A) (p b : Completion) :
    app (elements x) p ≤ b ↔ ∀ z ∈ members x, app p ((sets A).point z) ≤ b := by
  rw [elements,out,Orbit.shift_at,comp_apply,point_le]
  simp only [scan_le,Orbit.shift_at,present_at]
  constructor
  · intro h z hz
    obtain ⟨i,rfl⟩ := onto A x
    obtain ⟨j,hj,rfl⟩ := (Matching.member_at _ i).mp hz
    exact h i rfl j hj
  rintro h i rfl j hj
  exact h _ ((Matching.member_at _ i).mpr ⟨j,hj,rfl⟩)

theorem elements_mem (x : Universe A) (p : Completion) {z : Universe A} (h : z ∈ members x) :
    app p ((sets A).point z) ≤ app (elements x) p :=
  (elements_le _ _ _).mp le_rfl z h

theorem elements_test (x z : Universe A) :
    Signals (app (elements x) (app (sets A).test ((sets A).point z))) (z ∈ members x) := by
  constructor
  · intro h
    refine le_antisymm ((elements_le _ _ _).mpr fun i _ => ?_)
      (((sets A).same z).ge.trans (elements_mem _ _ h))
    by_cases e : z = i
    · rw [e,(sets A).same]
    rw [(sets A).diff _ _ e]
    exact embed_bot_le _
  intro h
  exact le_antisymm ((elements_le _ _ _).mpr fun i hi =>
    ((sets A).diff z i fun k => h (k ▸ hi)).le) (embed_bot_le _)

theorem elements_order (x y : Universe A) : elements x ≤ elements y ↔ members x ⊆ members y := by
  constructor
  · intro h z hz
    by_contra n
    have e := app_mono h (le_refl (app (sets A).test ((sets A).point z)))
    rw [(elements_test _ _).1 hz,(elements_test _ _).2 n] at e
    exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm e (embed_bot_le _)))
  intro h
  exact le_of_app_le fun p => (elements_le _ _ _).mpr fun _ hz => elements_mem _ p (h hz)

theorem elements_injective (A : DataPrograms α) : Function.Injective (elements (A := A)) :=
  fun x y h => members_injective A (Set.Subset.antisymm
    ((elements_order x y).mp h.le) ((elements_order y x).mp h.ge))

theorem elements_add (x y : A.Nodes) :
    elements (obj (add x y)) = app box ((sets A).point (obj x)) ⊔ elements (obj y) := by
  apply ext_app
  intro p
  rw [sup_app,box_at]
  apply le_antisymm
  · rw [elements_le,members_add]
    rintro z (rfl|h)
    · exact le_sup_left
    exact (elements_mem _ p h).trans le_sup_right
  apply sup_le
  · exact elements_mem _ p (by rw [members_add]; exact Set.mem_insert _ _)
  apply app_mono _ le_rfl
  rw [elements_order,members_add]
  exact Set.subset_insert _ _

theorem union_iff (x y : Universe A) :
    elements y = comp (elements x) (app C (out A)) ↔
      members y = ⋃ z ∈ members x, members z := by
  obtain ⟨t,ht⟩ := onto A x
  clear ht
  have h : ∃ i : α, True := by
    induction t using Insertion.induction with
    | e i => exact ⟨i,trivial⟩
    | a _ _ k _ => exact k
  obtain ⟨i,_⟩ := h
  obtain ⟨u,hu⟩ := union i x
  have k : elements u = comp (elements x) (app C (out A)) := by
    apply ext_app
    intro p
    rw [comp_apply]
    have v (b : Completion) : app (elements u) p ≤ b ↔
        app (elements x) (app (app C (out A)) p) ≤ b := by
      rw [elements_le,hu,elements_le]
      have e (z : Universe A) : app (app (app C (out A)) p) ((sets A).point z) =
          app (elements z) p := tran_apply _ _ _
      simp only [Set.mem_iUnion,e,elements_le]
      exact ⟨fun h z hz t ht => h _ ⟨z,hz,ht⟩,by rintro h t ⟨z,hz,ht⟩; exact h z hz t ht⟩
    exact le_antisymm ((v _).mpr le_rfl) ((v _).mp le_rfl)
  rw [← k,← hu,(elements_injective A).eq_iff,(members_injective A).eq_iff]

end Hstar.Observation.Completion.Insertion
