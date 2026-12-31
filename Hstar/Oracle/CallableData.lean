module

public import Hstar.Oracle.MembershipRelations
public import Hstar.Oracle.EnumeratedProjection
import Hstar.Oracle.CallbackModel
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder

/-! # Every point can itself implement a binary table on the points

A private argument reads the tag of a point. Ordinary data arguments
access the payload instead. Points remain distinct even if their
tables coincide. All programs constructed here live in the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Callable
open Shallow.Basis (concrete hd_pair tl_pair)
open Generation (box box_at)
open Hstar.Membership.Relations
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "BOT" => embed (⊥ : Behavior)
local infixl:70 " ▹ " => app
local infixr:60 " ◆ " => comp
variable {α : Type} (A : DataPrograms α)

def probe := K ▹ pair K BOT
def tag := concrete.tl ◆ (box ▹ probe)
def flag := concrete.hd ◆ (box ▹ probe)

/-- The special argument gives a negative flag and the tag. -/
def entry (a f : Completion) :=
  S ▹ (C ▹ flag ▹ pair (K ▹ I) a) ▹ (f ◆ tag)

theorem probe_at (a f : Completion) : entry a f ▹ probe = pair (K ▹ I) a := by
  rw [entry,subs_apply,tran_apply,flag,comp_apply,box_at]
  unfold probe
  rw [k_apply,hd_pair,k_apply]

theorem label (a f : Completion) : tag ▹ entry a f = a := by
  rw [tag,comp_apply,box_at,probe_at,tl_pair]

theorem apply (a f b g : Completion) : entry a f ▹ entry b g = f ▹ b := by
  conv => lhs; lhs; unfold entry
  rw [subs_apply,tran_apply,flag,comp_apply,box_at,probe_at,hd_pair,
    k_apply,identity_apply,comp_apply,label]

theorem programs (p : α → Completion) (h : ∀ i, tag ▹ p i = A.point i) :
    ∃ B : DataPrograms α, B.point = p := by
  obtain ⟨e,u⟩ := Callbacks.write A (fun i => (A.test ▹ A.point i) ◆ tag)
  refine ⟨⟨p,⨆ i, box ▹ p i,e ◆ tag,?_,?_,?_⟩,rfl⟩
  · intro f
    simp only [iSup_app_left,box_at]
  · intro i
    rw [comp_apply,h,u,comp_apply,h,A.same]
  intro i j ne
  rw [comp_apply,h,u,comp_apply,h,A.diff _ _ ne]

include A

/-- Arbitrary ternary data can be implemented with two applications
and no run-time table lookup operation. -/
theorem realize (r : α → α → α → Completion) :
    ∃ B : DataPrograms α, ∀ i x y, B.point i ▹ B.point x ▹ B.point y = r i x y := by
  choose g u using fun i x => Callbacks.write A (r i x)
  choose f v using fun i => Callbacks.write A (fun x => g i x ◆ tag)
  obtain ⟨B,h⟩ := programs A (fun i => entry (A.point i) (f i)) (fun _ => label ..)
  refine ⟨B,fun i x y => ?_⟩
  rw [h,apply,v,comp_apply,label,u]

theorem zeros (r : α → Rel α) :
    ∃ B : DataPrograms α, ∀ i x y,
      B.point i ▹ B.point x ▹ B.point y = BOT ↔ r i x y := by
  classical
  obtain ⟨B,h⟩ := realize A (fun i x y => if r i x y then BOT else I)
  refine ⟨B,fun i x y => ?_⟩
  rw [h]
  split
  · exact iff_of_true rfl ‹_›
  exact iff_of_false (fun k => Plotkin.idB_ne_bot (embedding.injective k)) ‹_›

end Hstar.Observation.Completion.Callable
