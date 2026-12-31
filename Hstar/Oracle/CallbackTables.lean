module

public import Hstar.Oracle.CallbackRows
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback

/-! # Reading the membership algebra from callbacks

Composition, join, and the formation of a constant row already have
ordinary program spellings. Only complements and transposes require
existence of another table.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Callbacks
open Generation (box_at)
open Hstar.Membership.Relations
local notation "BOT" => embed (⊥ : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local infixr:65 " ◆ " => comp
variable {α : Type} {A : DataPrograms α} {p q f g : Completion}

theorem Row.le (h : Row A p) : p ≤ q ↔ ∀ i, pt A i ≤ p → pt A i ≤ q :=
  ⟨fun k _ j => j.trans k,h q⟩

theorem Row.zero (h : Row A p) (x : Completion) :
    app p x = BOT ↔ ∀ i, pt A i ≤ p → app x (A.point i) = BOT := by
  constructor
  · intro k i t
    have j := (app_mono t (le_refl x)).trans_eq k
    rw [pt,box_at] at j
    exact le_antisymm j (embed_bot_le _)
  intro k
  conv_lhs => rw [← h.eq,collect,iSup_app_left]
  refine le_antisymm (iSup_le fun i => ?_) (embed_bot_le _)
  rw [iSup_app_left]
  exact iSup_le fun t => (box_at ..).le.trans_eq (k i t)

theorem Table.normal (h : Table A f) :
    A.rel A (edge A f) = A.space.projection.norm A.space.projection f := by
  apply A.rel_eq
  intro U i
  change app (app f (A.space.name U)) (A.point i) = BOT ↔ _
  rw [← point_apply,(h i).zero]
  exact forall_congr' fun j => imp_congr Iff.rfl (Set.ext_iff.mp (A.space.read_name U) j)

theorem Table.foundation (h : Table A f) :
    UniqueFix (A.project ◆ f ◆ A.project) ↔ WellFounded (rev (edge A f)) := by
  have a := A.rel_unique (edge A f)
  rw [h.normal] at a
  exact a

theorem Table.product_iff (h : Row A p) (k : Table A f) (j : α) :
    pt A j ≤ p ◆ f ↔ ∃ i, pt A i ≤ p ∧ pt A j ≤ pt A i ◆ f := by
  rw [← h.product k,collect_iff]
  rfl

theorem const_at (A : DataPrograms α) (a x : α) :
    pt A x ◆ K ◆ pt A a = pt A a := by
  apply ext_app
  intro u
  rw [point_apply,comp_apply,k_apply]

theorem const_table (A : DataPrograms α) (a : α) : Table A (K ◆ pt A a) :=
  fun i => by rw [const_at]; exact point_row _ _

theorem const_edge (A : DataPrograms α) (a : α) :
    edge A (K ◆ pt A a) = Const a := by
  apply same
  intro i j
  rw [edge,const_at,point_le]
  rfl

variable (A) (C : Completion → Prop) (E : Completion)

/-- The stock of tests may contain several programs with identical rows. -/
def Named (r : Rel α) := ∃ f, C f ∧ edge A f = r

/-- Members are compared as observers. -/
def mem (x y : α) := pt A x ≤ pt A y ◆ E

structure Tables : Prop where
  table : ∀ {f}, C f → Table A f
  membership : C E
  ext : ∀ i j, pt A i ◆ E = pt A j ◆ E → i = j
  constant : ∀ i, C (K ◆ pt A i)
  join : ∀ {f g}, C f → C g → C (f ⊔ g)
  comp : ∀ {f g}, C f → C g → C (f ◆ g)
  complement : ∀ {f}, C f → ∃ g, C g ∧ ∀ x y, pt A y ≤ pt A x ◆ g ↔ ¬pt A y ≤ pt A x ◆ f
  transpose : ∀ {f}, C f → ∃ g, C g ∧ ∀ x y, pt A y ≤ pt A x ◆ g ↔ pt A x ≤ pt A y ◆ f

variable {A C E}

theorem Tables.basis (h : Tables A C E) : Basis (mem A E) (Named A C) where
  ext a b k := h.ext a b ((h.table h.membership a).ext (h.table h.membership b) k)
  point a := ⟨_,h.constant a,const_edge A a⟩
  rows := ⟨_,h.membership,rfl⟩
  nor := by
    rintro _ _ ⟨f,i,rfl⟩ ⟨g,j,rfl⟩
    obtain ⟨k,t,u⟩ := h.complement (h.join i j)
    have e := ((h.table i).join (h.table j)).2
    refine ⟨k,t,same fun x y => (u x y).trans (not_congr ?_)⟩
    exact Iff.of_eq (congrFun (congrFun e x) y)
  cross := by
    rintro _ _ ⟨f,i,rfl⟩ ⟨g,j,rfl⟩
    obtain ⟨k,t,u⟩ := h.transpose j
    have e : edge A k = rev (edge A g) := same u
    refine ⟨_,h.comp i t,?_⟩
    rw [(h.table i).mul (h.table t),e]
    rfl

/-- Close a stock under agreement at all its data points. -/
def stock (A : DataPrograms α) (ok : Rel α → Prop) (f : Completion) :=
  Table A f ∧ ok (edge A f)

theorem stock_iff (A : DataPrograms α) (ok : Rel α → Prop) :
    Named A (stock A ok) = ok := by
  funext r
  apply propext
  constructor
  · rintro ⟨f,⟨_,i⟩,rfl⟩
    exact i
  intro h
  exact ⟨_,⟨table A r,by rw [read]; exact h⟩,read A r⟩

theorem stock_tables {e : Rel α} {ok : Rel α → Prop} (A : DataPrograms α)
    (h : Basis e ok) : Tables A (stock A ok) (A.relTable A (rev e)) where
  table i := i.1
  membership := ⟨table _ _,by rw [read]; exact h.rows⟩
  ext i j k := by
    apply h.ext
    intro x
    have a : edge A (A.relTable A (rev e)) i x ↔ edge A (A.relTable A (rev e)) j x := by
      simp only [edge,k]
    rw [read] at a
    exact a
  constant i := ⟨const_table _ _,by rw [const_edge]; exact h.point _⟩
  comp i j := ⟨i.1.comp j.1,by rw [i.1.mul j.1]; exact h.comp i.2 j.2⟩
  join i j := ⟨(i.1.join j.1).1,by rw [(i.1.join j.1).2]; exact h.join i.2 j.2⟩
  complement := by
    intro f i
    let r := fun x y => ¬edge A f x y
    refine ⟨_,⟨table A r,by rw [read]; exact h.neg i.2⟩,fun x y => ?_⟩
    exact Iff.of_eq (congrFun (congrFun (read A r) x) y)
  transpose := by
    intro f i
    let r := rev (edge A f)
    refine ⟨_,⟨table A r,by rw [read]; exact h.converse i.2⟩,fun x y => ?_⟩
    exact Iff.of_eq (congrFun (congrFun (read A r) x) y)

end Hstar.Observation.Completion.Callbacks
