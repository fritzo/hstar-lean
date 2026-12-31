module

public import Hstar.Oracle.IndexedTransfer

/-! # Induction on recursive programs from the set laws

An observer can name the stages which change its initial value.
Partial images turn that class into a set. Foundation then selects
a first change. No assumptions on application are used by this argument.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership.Relations
variable {A : Type} (o : Ops A)
local notation "Y" => Term.leastFixedPoint
local notation "BOT" => Term.bottom

def unchanged (r x : A) := o.ap r x = o.ap r (o.const BOT)

def valueAt (t f x : A) := o.ap (o.ap t x) f

structure Stages (z : A) (a : Carrier o z) (t : A) : Prop where
  limit : ∀ f r, unchanged o r (o.post Y f) ↔
    ∀ x : Carrier o z, edge o z x a → unchanged o r (valueAt o t f x.val)
  step : ∀ f r (x : Carrier o z), edge o z x a →
    (∀ y : Carrier o z, edge o z y a → edge o z y x →
      unchanged o r (o.ap f (valueAt o t f y.val))) →
    unchanged o r (valueAt o t f x.val)
  named : ∀ f r, ∃ i : Carrier o z, ∀ x : Carrier o z, edge o z x a →
    (table o z i x x ↔ ¬ unchanged o r (valueAt o t f x.val))

def Induction := ∀ f r, (∀ x, unchanged o r x → unchanged o r (o.ap f x)) →
    unchanged o r (o.post Y f)

variable {o} {z t : A} {a : Carrier o z}

theorem small_diagonal (m : Witness o z) (i a : Carrier o z) :
    Small (edge o z) (fun x => edge o z x a ∧ table o z i x x) := by
  have u := (laws_iff ..).mp m.2
  have d : Named (table o z) (table o z i) := ⟨i,rfl⟩
  obtain ⟨b,k⟩ := u.maps (u.meet u.eq d)
    (fun _ _ _ j l => j.1.symm.trans l.1) a
  refine ⟨b,fun x => (k x).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,j,rfl,l⟩
    exact ⟨j,l⟩
  exact fun j => ⟨x,j.1,rfl,j.2⟩

theorem Stages.induction (s : Stages o z a t) (m : Witness o z) : Induction o := by
  intro f r step
  rw [s.limit]
  intro x hx
  by_contra k
  obtain ⟨i,h⟩ := s.named f r
  obtain ⟨b,j⟩ := small_diagonal m i a
  obtain ⟨y,l,d⟩ := m.zfc.foundation b ⟨x,(j x).mpr ⟨hx,(h x hx).mpr k⟩⟩
  obtain ⟨hy,g⟩ := (j y).mp l
  apply (h y hy).mp g
  apply s.step _ _ _ hy
  intro w hw e
  apply step
  exact Classical.byContradiction fun n => d w ((j w).mpr ⟨hw,(h w hw).mpr n⟩) e

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
