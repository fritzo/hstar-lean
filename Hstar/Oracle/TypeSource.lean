module

public import Hstar.Oracle.OpenModel
public import Hstar.Oracle.ProjectionAlgebra
public import Hstar.Oracle.TestBand
import Hstar.Oracle.CompletedOrder

/-! # Types presented by partial images

To use a domain on the left of an arrow, it suffices to generate it.
A test on a parameter and an arbitrary decoding program suffice to turn
restricted comparison into ordinary comparison. This includes tests,
retracts, their images, and dependent sums.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)

structure Source where
  gate : Completion
  read : Completion
  test : Test gate

theorem true_test : Test (K ⋅ I) := by
  apply test_iff.mpr
  exact fun _ => .inr (.inl (k_apply ..))

namespace Source
variable (D : Source) {p f g x : Completion}

def Has (x : Completion) := ∃ i, Pass D.gate i ∧ D.read ⋅ i = x

def checked (a : Test p) : Source := ⟨p,I,a⟩

def image (f : Completion) : Source := ⟨K ⋅ I,f,true_test⟩

def map (f : Completion) : Source := ⟨D.gate,f ◆ D.read,D.test⟩

theorem checked_iff (a : Test p) : (checked a).Has x ↔ Pass p x := by
  simp only [Has,checked,identity_apply,exists_eq_right]

theorem image_iff : (image f).Has x ↔ ∃ i, f ⋅ i = x := by
  simp only [Has,image,Pass,k_apply,true_and]

theorem retract_iff (a : Projection) : (image a.pr).Has x ↔ a.pr ⋅ x = x := by
  rw [image_iff]
  exact ⟨by rintro ⟨i,rfl⟩; exact a.idem i,fun h => ⟨_,h⟩⟩

theorem map_iff : (D.map f).Has x ↔ ∃ y, D.Has y ∧ f ⋅ y = x := by
  constructor
  · rintro ⟨i,a,rfl⟩
    exact ⟨_,⟨i,a,rfl⟩,(comp_apply ..).symm⟩
  rintro ⟨_,⟨i,a,rfl⟩,rfl⟩
  exact ⟨i,a,comp_apply ..⟩

/-- Compare functions after precomposition on the admitted parameters. -/
def observe := S ⋅ D.gate ◆ (C ⋅ B ⋅ D.read)

theorem observe_at (f : Completion) : D.observe ⋅ f = keep D.gate (f ◆ D.read) := by
  rw [observe,comp_apply,tran_apply]
  rfl

theorem le_iff : D.observe ⋅ f ≤ D.observe ⋅ g ↔ ∀ x, D.Has x → f ⋅ x ≤ g ⋅ x := by
  rw [observe_at,observe_at,keep_le_iff D.test]
  simp only [comp_apply]
  constructor
  · rintro h _ ⟨i,a,rfl⟩
    exact h i a
  exact fun h i a => h _ ⟨i,a,rfl⟩

theorem eq_iff : D.observe ⋅ f = D.observe ⋅ g ↔ ∀ x, D.Has x → f ⋅ x = g ⋅ x := by
  simp only [le_antisymm_iff,D.le_iff,forall_and]

/-- Fibers need only be tests at genuine base points. -/
def total (q b : Completion) (j : ∀ x, D.Has x → Test (q ⋅ x)) : Source where
  gate := keep (D.gate ◆ hd) (keep (q ◆ D.read ◆ hd) tl)
  read := push (D.read ◆ hd) (keep (b ◆ D.read ◆ hd) tl)
  test := by
    apply (D.test.pull _).localize
    intro t a
    rw [Pass,comp_apply] at a
    rw [keep_apply,comp_apply,comp_apply]
    exact test_iff.mp (j _ ⟨_,a,rfl⟩) _

theorem total_iff {q b : Completion} (j : ∀ x, D.Has x → Test (q ⋅ x)) :
    (D.total q b j).Has x ↔
      ∃ y z, D.Has y ∧ (∃ i, Pass (q ⋅ y) i ∧ b ⋅ y ⋅ i = z) ∧ pair y z = x := by
  simp only [Has,total,pass_keep (D.test.pull _)]
  simp only [Pass,comp_apply,push_at,keep_apply]
  constructor
  · rintro ⟨t,⟨a,k⟩,rfl⟩
    exact ⟨_,_,⟨_,a,rfl⟩,⟨_,k,rfl⟩,rfl⟩
  rintro ⟨_,_,⟨i,h,rfl⟩,⟨u,k,rfl⟩,rfl⟩
  exact ⟨pair i u,by rw [hd_pair,tl_pair]; exact ⟨h,k⟩,by rw [hd_pair,tl_pair]⟩

end Source
end Dependent
end Hstar.Observation.Completion
