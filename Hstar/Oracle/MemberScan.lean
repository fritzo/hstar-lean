module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.MatchingPrograms

/-! # Membership induction on insertion trees

Interpret every leaf as empty and a fork as insertion into its right
subtree. One finite program scans the members. Applying it to a predicate
gives the premise box, and applying it to tree equality gives the edge test.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
open Generation Generation.Trees DataPrograms
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

variable {α : Type} {A : DataPrograms α}

def empty (A : DataPrograms α) (x : α) : A.Nodes :=
  ⟨app leaf (A.point x),.seed ⟨_,⟨x,rfl⟩,rfl⟩⟩

def add (x y : A.Nodes) : A.Nodes :=
  ⟨app (app fork x.val) y.val,.fork x.property y.property⟩

@[elab_as_elim]
theorem induction {P : A.Nodes → Prop} (e : ∀ i, P (empty A i))
    (a : ∀ x y, P x → P y → P (add x y)) (x : A.Nodes) : P x := by
  obtain ⟨t,h⟩ := x
  induction h with
  | seed h =>
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := h
    exact e i
  | fork hx hy ix iy => exact a ⟨_,hx⟩ ⟨_,hy⟩ ix iy

def scan := comp Y (comp (app B (app dispatch BOT)) (comp C (comp (app B B) (app B J))))

def scanTerm : Term :=
  .comp .leastFixedPoint (.comp (.app .b (.app DataTerms.dispatch .bottom))
    (.comp .c (.comp (.app .b .b) (.app .b .j))))

theorem value_scan : DataTerms.value scanTerm = scan := by
  simp only [scanTerm,DataTerms.value_comp,DataTerms.value_app,DataTerms.value_bot]
  rfl

theorem unfold_scan (p : Completion) :
    app scan p = casesOf BOT (app (app C (comp B (comp J p))) (app scan p)) := by
  have fix (u : Completion) : app Y u = app u (app Y u) := by
    approximate_completion
    simp only [Behavior.leastFixedPoint_apply]
    exact Behavior.fixed_unfold _
  rw [scan,comp_apply,comp_apply,comp_apply,comp_apply]
  conv_lhs => rw [fix]
  change app (comp (app dispatch BOT) (app C (comp B (comp J p)))) _ = _
  rw [comp_apply,dispatch_at]

theorem scan_empty (p : Completion) (i : α) :
    app (app scan p) (empty A i).val = BOT := by
  rw [unfold_scan,empty,cases_leaf,bot_apply]

theorem scan_add (p : Completion) (x y : A.Nodes) :
    app (app scan p) (add x y).val = app p x.val ⊔ app (app scan p) y.val := by
  conv_lhs => rw [unfold_scan]
  rw [add,cases_fork,tran_apply,comp_apply,comp_apply]
  change app (comp (app J (app p x.val)) (app scan p)) y.val = _
  rw [comp_apply,j_apply]

def edge (A : DataPrograms α) := app scan A.trees.test

def Child (x y : A.Nodes) := app (app (edge A) x.val) y.val ≠ BOT

theorem child_empty (i : α) (x : A.Nodes) : ¬ Child (empty A i) x := by
  rw [Child,edge,scan_empty,bot_apply]
  exact fun h => h rfl

theorem zero_join (p q : Completion) : p ⊔ q = BOT ↔ p = BOT ∧ q = BOT :=
  ⟨fun h => ⟨le_antisymm (le_sup_left.trans h.le) (embed_bot_le _),
    le_antisymm (le_sup_right.trans h.le) (embed_bot_le _)⟩,
    fun ⟨e,f⟩ => by rw [e,f,sup_idem]⟩

theorem test_zero (x y : A.Nodes) : app (app A.trees.test x.val) y.val = BOT ↔ x ≠ y := by
  refine ⟨?_,A.trees.diff x y⟩
  rintro h rfl
  exact Plotkin.idB_ne_bot (embedding.injective ((A.trees.same x).symm.trans h))

theorem child_add (x y z : A.Nodes) : Child (add x y) z ↔ x = z ∨ Child y z := by
  rw [Child,edge,scan_add,sup_app,ne_eq,zero_join,test_zero]
  exact ⟨fun h => or_iff_not_imp_left.mpr fun ne e => h ⟨ne,e⟩,
    fun h ⟨ne,e⟩ => h.elim ne (fun k => k e)⟩

theorem edges (A : DataPrograms α) : Matching.Edge A.trees Child (edge A) := by
  intro x z p
  change app (app (app (edge A) x.val) z.val) p = BOT ↔ _
  induction x using Insertion.induction with
  | e i => rw [edge,scan_empty,bot_apply,bot_apply]; simp [child_empty]
  | a x y _ ih =>
    rw [edge,scan_add,sup_app,sup_app,zero_join,child_add]
    change (_ ∧ app (app (app (edge A) y.val) z.val) p = BOT) ↔ _
    rw [ih]
    by_cases h : x = z
    · subst z
      have eq : app (app A.trees.test x.val) x.val = I := A.trees.same x
      rw [eq,identity_apply]
      simp only [true_or, forall_const, and_iff_left_iff_imp]
      exact fun h _ => h
    rw [(test_zero _ _).mpr h,bot_apply]
    simp [h]

theorem reads (A : DataPrograms α) : Matching.Reads A.trees A.trees scan Child := by
  intro p x
  change app (app scan p) x.val = BOT ↔ ∀ j, Child x j → app p j.val = BOT
  induction x using Insertion.induction with
  | e i => simp only [scan_empty,child_empty,false_implies,implies_true]
  | a x y _ ih =>
    rw [scan_add,zero_join,ih]
    simp [child_add,or_imp,forall_and]

theorem induction_members {P : A.Nodes → Prop}
    (step : ∀ x, (∀ y, Child x y → P y) → P x) (x : A.Nodes) : P x := by
  suffices h : P x ∧ ∀ y, Child x y → P y from h.1
  induction x using Insertion.induction with
  | e i =>
    have z : ∀ y, Child (empty A i) y → P y := fun y h => (child_empty i y h).elim
    exact ⟨step _ z,z⟩
  | a x y ix iy =>
    have k : ∀ z, Child (add x y) z → P z := by
      intro z h
      exact (child_add x y z).mp h |>.elim (fun e => e ▸ ix.1) (iy.2 z)
    exact ⟨step _ k,k⟩

theorem total (A : DataPrograms α) : A.trees.space.projection.Total scan := by
  rw [PredicateSpace.total_iff]
  apply Set.eq_univ_of_forall
  apply induction_members
  intro x h
  exact (A.trees.space.op A.trees.space scan).map_lfp.le
    (((reads A).box _ x).mpr h)

end Hstar.Observation.Completion.Insertion
