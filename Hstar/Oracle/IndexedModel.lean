module

import Hstar.Oracle.GraphRepresentation
import Hstar.Oracle.CallbackModel
public import Hstar.Oracle.IndexedTransfer
import Hstar.Oracle.CompletedOrder

/-! # Realize the indexed language by ordinary callback tables -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership Hstar.Membership.Relations
open Shallow.Basis (hd_pair tl_pair)
open Work (first_value second_value)
open DataTerms (value value_app)
open Formal (first second)
variable {α β : Type} {n : Nat}

theorem Rule.transport {e : Rel α} {r : Rel β} {c : α → Rel α} {d : β → Rel β}
    (f : α ≃ β) (h : ∀ x y, r (f x) (f y) ↔ e x y)
    (k : ∀ i x y, d (f i) (f x) (f y) ↔ c i x y) (v : Fin n → α) (p : Rule n) :
    p.trueAt r d (f ∘ v) ↔ p.trueAt e c v := by
  induction p with
  | eq => exact f.injective.eq_iff
  | mem => exact h _ _
  | entry => exact k _ _ _
  | neg _ ih => exact not_congr (ih v)
  | meet _ _ ih jh => exact and_congr (ih v) (jh v)
  | @all n p ih =>
    rw [trueAt,trueAt,← f.forall_congr_right]
    apply forall_congr'
    intro x
    have a : (Fin.cases (f x) (f ∘ v) : Fin (n + 1) → β) = f ∘ Fin.cases x v := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [a,ih]

def pack (e c d x : Completion) := pair (pair e c) (pair d x)

theorem test_pack (e c d a x : Completion) :
    accepts concrete (pack e c d a) x ↔ app d x = app Generation.box x := by
  simp only [accepts,recognizer,concrete,first_value,second_value,pack,tl_pair,hd_pair,box,value_app]
  rfl

theorem member_at (f x y : Completion) :
    relates concrete f x y ↔ app Generation.box y ≤ comp (app Generation.box x) f := by
  simp only [relates,concrete,combine,row,box,value_app]
  exact (iff_of_eq (congrArg (fun t => t = _) (j_apply ..))).trans sup_eq_right

/-- Arbitrary external assignments to these data have completed names. -/
def Addresses (z : Completion) :=
  ∀ g : Carrier concrete z → Completion, ∃ t, ∀ x, app t x.val = g x

theorem realize (A : DataPrograms α) (e : Rel α) (c : α → Rel α) (a : α) :
    ∃ (z : Completion) (f : α ≃ Carrier concrete z), Addresses z ∧ accepts concrete z (point concrete z) ∧
      (∀ i j, edge concrete z (f i) (f j) ↔ e i j) ∧
      ∀ i j k, table concrete z (f i) (f j) (f k) ↔ c i j k := by
  obtain ⟨u,h⟩ := Callbacks.write A (fun i => A.relTable A (c i))
  let z := pack (A.relTable A (rev e)) u (Direct.recognize A) (A.point a)
  have r (x : Completion) : accepts concrete z x ↔ ∃ i, A.point i = x :=
    (test_pack ..).trans (Direct.recognize_at A _)
  let f : α → Carrier concrete z := fun i => ⟨_,(r _).mpr ⟨i,rfl⟩⟩
  have b : Function.Bijective f :=
    ⟨fun _ _ k => A.injective (congrArg Subtype.val k),fun x => by
      obtain ⟨i,k⟩ := (r _).mp x.property
      exact ⟨i,Subtype.ext k⟩⟩
  refine ⟨z,Equiv.ofBijective f b,?_,(r _).mpr ⟨a,?_⟩,?_,?_⟩
  · intro g
    obtain ⟨t,k⟩ := Callbacks.write A (g ∘ f)
    refine ⟨t,fun x => ?_⟩
    obtain ⟨i,rfl⟩ := b.surjective x
    exact k i
  · simp only [point,concrete,z,pack,second_value,tl_pair]
  · intro i j
    rw [edge,member_at]
    have m : sets concrete z = A.relTable A (rev e) := by
      simp only [sets,z,pack,concrete,first_value,hd_pair]
    rw [m]
    change Callbacks.edge A _ j i ↔ _
    rw [Callbacks.read]
    rfl
  intro i j k
  rw [table,member_at]
  have m : stock concrete z (A.point i) = A.relTable A (c i) := by
    simp only [stock,z,pack,concrete,first_value,second_value,hd_pair,tl_pair,h]
  change Callbacks.edge A (stock concrete z (A.point i)) j k ↔ _
  rw [m,Callbacks.read]

theorem realize_model (A : DataPrograms α) (e : Rel α) (c : α → Rel α) (a : α)
    (h : Universe e (Named c)) :
    ∃ z, Witness concrete z ∧ Addresses z ∧ ∀ p, holds (edge concrete z) p ↔ holds e p := by
  obtain ⟨z,f,w,i,j,k⟩ := realize A e c a
  have m (p : Rule 0) : p.trueAt (edge concrete z) (table concrete z) Fin.elim0 ↔
      p.trueAt e c Fin.elim0 := by
    have u := Rule.transport f j k Fin.elim0 p
    rwa [show f ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 by funext a; exact a.elim0] at u
  refine ⟨z,⟨i,fun p l => (m p).mpr ((laws_iff e c).mpr h p l)⟩,w,fun p => ?_⟩
  exact ((Rule.ofFormula_iff _ (table concrete z) _ p).symm.trans (m _)).trans
    (Rule.ofFormula_iff ..)

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
