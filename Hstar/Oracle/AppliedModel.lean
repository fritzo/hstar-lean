module

public import Hstar.Oracle.AppliedTheory
public import Hstar.Oracle.ClassDomain
import Hstar.Oracle.CallableData
import Hstar.Oracle.SelectionModel
import Hstar.Oracle.GraphRepresentation
import Hstar.Oracle.CallbackModel

/-! # Realize a stock with membership implemented by one of the points -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Hstar.Membership Hstar.Membership.Relations
open Indexed (Rule Models box build single)
namespace Applying
open Formal (first second)
variable {A : Type} {n : Nat}
local notation "BOT" => Term.bottom

open Classes
open Indexed.Selection (Good)
open Shallow.Basis (hd_pair tl_pair)
open Work (first_value second_value)
open DataTerms (value value_app)

def Addresses (z : Completion) :=
  ∀ g : Data concrete z → Completion, ∃ t, ∀ x, app t x.val = g x

theorem realize (B : DataPrograms A) (c : A → Rel A) (m : A) :
    ∃ (z : Completion) (f : A ≃ Data concrete z), Addresses z ∧
      accepts concrete z (head concrete z) ∧
      (∀ i j, edge concrete z (f i) (f j) ↔ c m j i) ∧
      ∀ i x y, table concrete z (f i) (f x) (f y) ↔ c i x y := by
  obtain ⟨P,p⟩ := Callable.zeros B c
  let z := pair (P.point m) (Direct.recognize P)
  have a (x : Completion) : accepts concrete z x ↔ ∃ i, P.point i = x := by
    simp only [accepts,concrete,second_value,z,tl_pair,box,value_app]
    exact Direct.recognize_at P _
  have k : head concrete z = P.point m := by simp only [head,concrete,first_value,z,hd_pair]
  let g : A → Data concrete z := fun i => ⟨_,(a _).mpr ⟨i,rfl⟩⟩
  have r : Function.Bijective g :=
    ⟨fun _ _ e => P.injective (congrArg Subtype.val e),fun x => by
      obtain ⟨i,e⟩ := (a _).mp x.property
      exact ⟨i,Subtype.ext e⟩⟩
  refine ⟨z,Equiv.ofBijective g r,?_,?_,?_,?_⟩
  · intro u
    obtain ⟨t,h⟩ := Callbacks.write P (u ∘ g)
    refine ⟨t,fun x => ?_⟩
    obtain ⟨i,rfl⟩ := r.surjective x
    exact h i
  · rw [k]
    exact (g m).property
  · intro i j
    rw [edge,k,zero,show concrete.const BOT = _ from DataTerms.value_bot]
    exact p m j i
  intro i x y
  rw [table,zero,show concrete.const BOT = _ from DataTerms.value_bot]
  exact p i x y

universe u

theorem wellFoundedModel :
    ∃ z, Witness concrete z ∧ Addresses z ∧ WellFounded (edge concrete z) ∧
      ∀ p, holds (edge concrete z) p ↔ holds (belongs Domain.mem.{u}) p := by
  obtain ⟨e,c,wf,h⟩ := Indexed.Selection.wellFoundedPresentation.{u}
  obtain ⟨m,k⟩ := ((Indexed.Selection.iff ..).mp h.1).rows
  obtain ⟨z,f,r,j,a,l⟩ := realize (DataPrograms.iterates Shallow.Splits.identity) c m
  rw [k] at a
  have b := Indexed.Selection.transport f a l h
  refine ⟨z,⟨j,fun _ i => b.1 _ (subset i)⟩,r,?_,b.2⟩
  apply (InvImage.wf f.symm wf).mono
  intro x y i
  exact (a (f.symm x) (f.symm y)).mp (by simpa using i)

theorem intended :
    ∃ z, Witness concrete z ∧ Addresses z ∧
      ∀ p, holds (edge concrete z) p ↔ holds (belongs Domain.mem.{u}) p := by
  obtain ⟨z,h,a,_,k⟩ := wellFoundedModel.{u}
  exact ⟨z,h,a,k⟩

theorem sound (b : Bool) : Work.Certified (theory b) := by
  obtain ⟨z,m,_⟩ := intended.{0}
  exact (Key.sound b _).mpr ((premise_iff concrete).mpr ⟨z,m⟩)

theorem zfc (b : Bool) (p : Sentence) :
    let goal := Work.Proves (theory b) (Key.query (conclusion p))
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{u}) p) := by
  refine ⟨translate b,fun d => ?_⟩
  obtain ⟨z,m,_,k⟩ := intended.{u}
  exact (k p).mp (((conclusion_iff concrete p).mp ((Key.valid _).mp (d.sound (sound b)))).2 z m)

end Applying
end Hstar.Observation.Completion.Reflection.FirstOrder
