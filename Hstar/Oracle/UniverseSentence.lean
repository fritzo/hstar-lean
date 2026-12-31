module

public import Hstar.Oracle.SetLift
import Hstar.Oracle.SetLiftClosure
public import Hstar.Oracle.RowTheory

/-! # A membership sentence for a universe containing an inductive set

The image clause ranges over arbitrary graphs of the ambient model.
The quantifiers testing subsets for the power set also remain external.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Classes (defines every someIn sub)
universe u
variable {α : Type u} (e : α → α → Prop)

/-- In the context graph, input set, universe, require single-valuedness
on inputs in the set and outputs in the universe. -/
def functional : Formula 3 :=
  every 1 (every 3 (every 4 (.imp
    (.and (Rows.cell 3 2 1) (Rows.cell 3 2 0)) (.eq 1 0))))

def images : Formula 1 :=
  every 0 (.all (.imp functional
    (someIn 2 (defines 0 (.and (.mem 0 4) (someIn 3 (Rows.cell 3 0 1)))))))

def closed : Formula 1 :=
  .and (every 0 (sub 0 1))
    (.and (every 0 (every 1 (someIn 2 (Classes.pair 0 2 1))))
      (.and (every 0 (someIn 1 (Classes.union 0 1)))
        (.and (every 0 (someIn 1 (defines 0 (sub 0 2)))) images)))

def universeAt : Formula 1 :=
  .and closed (someIn 0 (.and (someIn 0 (.all (.neg (.mem 0 1))))
    (every 0 (someIn 1 (defines 0 (.or (.mem 0 2) (.eq 0 2)))))))

def one : Sentence := .ex universeAt

/-- The semantic obligations with arguments named rather than numbered. -/
structure Closed (U : α) : Prop where
  transitive : ∀ x, e x U → ∀ y, e y x → e y U
  pair : ∀ x, e x U → ∀ y, e y U → ∃ a, e a U ∧ ∀ z, e z a ↔ z = x ∨ z = y
  union : ∀ x, e x U → ∃ a, e a U ∧ ∀ z, e z a ↔ ∃ w, e w x ∧ e z w
  power : ∀ x, e x U → ∃ a, e a U ∧ ∀ z, e z a ↔ ∀ w, e w z → e w x
  images : ∀ x, e x U → ∀ c,
    (∀ i, e i x → ∀ y, e y U → ∀ z, e z U → Rows.Cell e c i y ∧ Rows.Cell e c i z → y = z) →
    ∃ a, e a U ∧ ∀ y, e y a ↔ e y U ∧ ∃ i, e i x ∧ Rows.Cell e c i y

def WithInfinity (U : α) := ∃ a, e a U ∧ (∃ b, e b a ∧ ∀ x, ¬e x b) ∧
  ∀ x, e x a → ∃ y, e y a ∧ ∀ z, e z y ↔ e z x ∨ z = x

theorem universe_iff (v : Fin 1 → α) :
    universeAt.trueAt e v ↔ Closed e (v 0) ∧ WithInfinity e (v 0) := by
  refine and_congr ?_ Iff.rfl
  exact ⟨fun ⟨i,j,k,l,m⟩ => ⟨i,j,k,l,m⟩,
    fun h => ⟨h.transitive,h.pair,h.union,h.power,h.images⟩⟩

def relation (x y : ZFSet.{u}) := x ∈ y

theorem level_closed : Closed relation level.{u} := by
  constructor
  · exact fun _ h _ k => transitive h k
  · intro x i y j
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
    obtain ⟨b,rfl⟩ := ZFSet.mem_range.mp j
    refine ⟨_,inside ({a,b} : ZFSet.{u}),fun z => ?_⟩
    rw [pair]
    exact ZFSet.mem_pair
  · intro x i
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
    refine ⟨_,inside (ZFSet.sUnion a),fun z => ?_⟩
    rw [union]
    exact ZFSet.mem_sUnion
  · intro x i
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
    refine ⟨_,inside a.powerset,fun z => ?_⟩
    rw [power]
    exact ZFSet.mem_powerset.trans ⟨fun h _ j => h j,fun h _ j => h _ j⟩
  intro x i c f
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
  exact image (Rows.Cell relation c) a fun i j y k z l p q => f i j y k z l ⟨p,q⟩

theorem level_infinite : WithInfinity relation level.{u} := by
  refine ⟨_,inside ZFSet.omega,⟨_,(reflects ..).mpr ZFSet.omega_zero,?_⟩,?_⟩
  · intro x
    rw [empty]
    exact ZFSet.notMem_empty _
  intro x i
  obtain ⟨a,j,rfl⟩ := (member ..).mp i
  refine ⟨_,(reflects ..).mpr (ZFSet.omega_succ j),fun z => ?_⟩
  rw [successor]
  exact ZFSet.mem_insert_iff.trans or_comm

theorem one_model : holds relation.{u+1} one :=
  ⟨level.{u},(universe_iff _ _).mpr ⟨level_closed,level_infinite⟩⟩

end Hstar.Membership.Hierarchy
