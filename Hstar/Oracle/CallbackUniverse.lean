module

public import Hstar.Oracle.CallbackTables
public import Hstar.Oracle.RowZFC
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # An algebra of set operations phrased entirely on callbacks

The small rows are the observations of points through E. Only these
rows, and only tables from the chosen stock, are subject to replacement.
Foundation is fixed point uniqueness. All schemas are consequences.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Callbacks
open Hstar.Membership Hstar.Membership.Relations
local notation "BOT" => embed (⊥ : Behavior)
local infixr:65 " ◆ " => comp
variable {α : Type} (A : DataPrograms α) (C : Completion → Prop) (E : Completion)
local notation "b(" x ")" => pt A x
local notation "m(" x ")" => (pt A x ◆ E)

def SmallRow (r : Completion) := ∃ x, m(x) = r

def PartialMap (f : Completion) :=
  ∀ x y z, b(y) ≤ b(x) ◆ f → b(z) ≤ b(x) ◆ f → y = z

def Inductive :=
  ∃ a, (∃ z, b(z) ≤ m(a) ∧ m(z) = BOT) ∧
    ∀ x, b(x) ≤ m(a) → ∃ y, b(y) ≤ m(a) ∧ m(y) = m(x) ⊔ b(x)

def Choice :=
  ∀ a, (∀ x, b(x) ≤ m(a) → ∃ u, b(u) ≤ m(x)) →
    (∀ x, b(x) ≤ m(a) → ∀ y, b(y) ≤ m(a) →
      (∃ z, b(z) ≤ m(x) ∧ b(z) ≤ m(y)) → x = y) →
    ∃ t, ∀ x, b(x) ≤ m(a) → ∃ u, b(u) ≤ m(x) ∧ b(u) ≤ m(t) ∧
      ∀ v, b(v) ≤ m(x) → b(v) ≤ m(t) → v = u

structure World : Prop extends Tables A C E where
  maps : ∀ {f}, C f → PartialMap A f → ∀ a, SmallRow A E (m(a) ◆ f)
  union : ∀ a, SmallRow A E (m(a) ◆ E)
  power : ∀ a, ∃ t, ∀ x, b(x) ≤ m(t) ↔ m(x) ≤ m(a)
  infinity : Inductive A E
  choice : Choice A E
  foundation : UniqueFix (A.project ◆ E ◆ A.project)

variable {A C E} {r f : Completion}

theorem point_ne (A : DataPrograms α) (x : α) : ¬pt A x ≤ BOT := by
  intro h
  have k := app_mono h (le_refl (app A.test (A.point x)))
  rw [pt,Generation.box_at,A.same,bot_apply] at k
  exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm k (embed_bot_le _)))

theorem Row.empty (i : Row A r) : r = BOT ↔ ∀ x, ¬pt A x ≤ r :=
  ⟨fun h x => h.symm ▸ point_ne A x,fun h =>
    le_antisymm (i _ fun x k => (h x k).elim) (embed_bot_le _)⟩

namespace Tables
variable (h : Tables A C E)
include h

theorem small_iff (i : Row A r) :
    SmallRow A E r ↔ Small (mem A E) (fun j => pt A j ≤ r) :=
  ⟨fun ⟨x,k⟩ => ⟨x,fun j => by rw [mem,k]⟩,
    fun ⟨x,k⟩ => ⟨x,(h.table h.membership x).ext i k⟩⟩

theorem image_iff (i : C f) (a : α) :
    SmallRow A E (m(a) ◆ f) ↔
      Small (mem A E) (fun j => ∃ x, mem A E x a ∧ edge A f x j) := by
  rw [h.small_iff ((h.table h.membership a).comp (h.table i))]
  simp only [Table.product_iff (h.table h.membership a) (h.table i),mem,edge]

theorem maps_iff :
    (∀ {f}, C f → PartialMap A f → ∀ a, SmallRow A E (m(a) ◆ f)) ↔
      Images (mem A E) (Named A C) := by
  constructor
  · rintro k _ ⟨f,i,rfl⟩ j a
    exact (h.image_iff i _).mp (k i j a)
  intro k f i j a
  exact (h.image_iff i _).mpr (k ⟨f,i,rfl⟩ j a)

theorem power_iff (a t : α) :
    (∀ x, b(x) ≤ m(t) ↔ m(x) ≤ m(a)) ↔
      ∀ x, mem A E x t ↔ ∀ y, mem A E y x → mem A E y a :=
  forall_congr' fun x => iff_congr Iff.rfl (h.table h.membership x).le

theorem infinity_iff : Inductive A E ↔ Limit (mem A E) := by
  have k := h.table h.membership
  have step (x y : α) : m(y) = m(x) ⊔ b(x) ↔
      ∀ z, mem A E z y ↔ mem A E z x ∨ z = x := by
    constructor
    · intro j z
      rw [mem,j,(k x).join_iff (point_row A x),point_le,show x = z ↔ z = x from eq_comm]
      rfl
    intro j
    apply (k y).ext ((k x).join (point_row A x))
    intro z
    rw [(k x).join_iff (point_row A x),point_le,show x = z ↔ z = x from eq_comm]
    exact j z
  simp only [Inductive,Limit,mem,(k _).empty,step]

theorem world_iff : World A C E ↔
    Universe (mem A E) (Named A C) ∧ WellFounded (mem A E) := by
  have k := (h.table h.membership).foundation
  constructor
  · intro t
    have wf : WellFounded (mem A E) := k.mp t.foundation
    refine ⟨⟨h.basis,h.maps_iff.mp t.maps,fun a =>
      (h.image_iff h.membership a).mp (t.union a),?_,h.infinity_iff.mp t.infinity,?_,t.choice⟩,wf⟩
    · intro a
      obtain ⟨b,j⟩ := t.power a
      exact ⟨b,(h.power_iff a b).mp j⟩
    intro a l
    obtain ⟨x,m,t⟩ := wf.has_min {x | mem A E x a} l
    exact ⟨x,m,t⟩
  rintro ⟨u,w⟩
  refine ⟨h,h.maps_iff.mpr u.maps,fun a => (h.image_iff h.membership a).mpr (u.union a),
    ?_,h.infinity_iff.mpr u.limit,u.choice,k.mpr w⟩
  intro a
  obtain ⟨b,j⟩ := u.power a
  exact ⟨b,(h.power_iff a b).mpr j⟩

end Tables

theorem World.zfc (w : World A C E) : ZFC (mem A E) := ((w.toTables.world_iff.mp w).1).zfc

theorem stock_world (A : DataPrograms α) {e : Rel α} {ok : Rel α → Prop}
    (u : Universe e ok) (w : WellFounded e) :
    World A (stock A ok) (A.relTable A (rev e)) := by
  apply (stock_tables A u.toBasis).world_iff.mpr
  have k : mem A (A.relTable A (rev e)) = e :=
    congrArg rev (read A (rev e))
  rw [k,stock_iff]
  exact ⟨u,w⟩

end Hstar.Observation.Completion.Callbacks
