module

public import Hstar.Oracle.ApartReduction
public import Hstar.Oracle.ProjectiveStreams
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ReflectionDiagonal

/-! # Classification of all one-atom simple types under program substitution

There is a finite reduction exactly when type order does not decrease.
Allowing a completed program as reduction gives exactly the same comparison.
This concerns inverse images of membership, not inclusion or typed maps.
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
open Reflection
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "PAIR" => embed (Algebra.denote Term.pair)
open DataTerms (value value_comp)
namespace Simple

/-- A change of presentation. Correct when the source order is at most
the target order. -/
def translate (a b : Simple) : Term :=
  if b.order = 0 then Term.identity else
    Term.comp b.reduce (Term.comp (Merge.pad (b.order - max a.order 1) (max a.order 1)) a.compile)

variable {a b : Simple}

theorem translate_iff (h : a.order ≤ b.order) (x : Completion) :
    a.Has x ↔ b.Has (value (translate a b) ⋅ x) := by
  rw [translate]
  split
  next z =>
    rw [show value .identity = I from rfl,identity_apply,zero z,zero (by omega : a.order = 0)]
  next z =>
    have i : max a.order 1 ≤ b.order := by omega
    rw [value_comp,comp_apply,reduction (by omega),value_comp,comp_apply,a.correct x]
    symm
    simpa only [Nat.add_sub_of_le i] using
      Merge.pad_at (b.order - max a.order 1) (max a.order 1) (value a.compile ⋅ x)

theorem complete (i : 0 < a.order) (P : Completion → Prop) :
    (∃ f, ∀ x, P x ↔ a.Has (f ⋅ x)) ↔ Defines a.order P := by
  constructor
  · rintro ⟨f,h⟩
    exact ((rank i).precomp f).congr fun x => (h x).symm
  rintro ⟨q,h⟩
  exact ⟨value a.reduce ◆ q,fun x => by rw [comp_apply,reduction i,h]⟩

theorem sharp {n : ℕ} (i : n < a.order) : ¬ Defines n a.Has := by
  intro u
  apply no_lowering i
  exact (u.precomp (value a.reduce)).congr fun x => reduction (a := a) (by omega) x

theorem reflects_order {q : Completion} (h : ∀ x, a.Has x ↔ b.Has (q ⋅ x)) :
    a.order ≤ b.order := by
  by_contra! lt
  by_cases z : b.order = 0
  · rw [zero z] at h
    have i : 0 < a.order := by omega
    have lift : Defines a.order (Holds 0) :=
      (show Defines 0 (Holds 0) from ⟨I,fun x => by rw [identity_apply]⟩).weaken i.le
    obtain ⟨f,k⟩ := (complete i _).mpr lift
    apply no_negator (Holds 0)
    refine ⟨q ◆ f,fun x => ?_⟩
    rw [k x,h,comp_apply]
    change (¬ ¬ Holds 0 _) ↔ _
    exact not_not
  exact sharp lt (((rank (a := b) (by omega)).precomp q).congr fun x => (h x).symm)

theorem classification (a b : Simple) :
    (∃ q, ∀ x, a.Has x ↔ b.Has (q ⋅ x)) ↔ a.order ≤ b.order :=
  ⟨fun ⟨_,h⟩ => reflects_order h,fun h => ⟨_,translate_iff h⟩⟩

theorem finite_classification (a b : Simple) :
    (∃ q : Term, ∀ x, a.Has x ↔ b.Has (value q ⋅ x)) ↔ a.order ≤ b.order :=
  ⟨fun ⟨_,h⟩ => reflects_order h,fun h => ⟨_,translate_iff h⟩⟩

open StreamOrder

theorem streams {α : Type} [TopologicalSpace α] [DiscreteTopology α] [PolishSpace α]
    {letters : α → Completion} (ha : Separated letters) {n : ℕ}
    (o : a.order = n + 1) (P : Set (ℕ → α)) :
    (∃ f, ∀ s x, Names letters s x → (s ∈ P ↔ a.Has (f ⋅ x))) ↔ Universal n P := by
  rw [← atLevel_iff ha]
  have i : 0 < a.order := by omega
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨q,k⟩ := rank i
    rw [o] at k
    exact ⟨q ◆ f,fun s x j => by rw [comp_apply,h s x j,k]⟩
  rintro ⟨q,h⟩
  exact ⟨value a.reduce ◆ q,fun s x j => by rw [comp_apply,reduction i,o,h s x j]⟩

end Simple
end Dependent
end Hstar.Observation.Completion
