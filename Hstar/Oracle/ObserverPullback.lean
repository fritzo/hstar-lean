module

public import Hstar.Oracle.OrbitObservers
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # When intersections of retracts are again observable -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
variable {d e f g x y z w a b r : Completion}

open Cut.OpenModel (hd push push_at hd_pair)

/-- Where a program is already in canonical form. -/
def fixed (f : Completion) : Set Completion := {x | f •ₐ x = x}

theorem observe_fixed (i : f ○ f = f) : Observes (fixed f) (C •ₐ B •ₐ f) := by
  have h : fixed f = Set.range (app f) := by
    ext x
    change f •ₐ x = x ↔ _
    constructor
    · intro a
      exact ⟨x,a⟩
    rintro ⟨z,rfl⟩
    rw [← comp_apply,i]
  rw [h]
  exact observes_range _

theorem commute (i : f ○ f = f) (j : g ○ g = g) (h : f ○ g = g ○ f) :
    Observes (fixed f ∩ fixed g) (C •ₐ B •ₐ (f ○ g)) := by
  have a (x : Completion) : f •ₐ ((f ○ g) •ₐ x) = (f ○ g) •ₐ x := by
    rw [comp_apply,← comp_apply f f,i]
  have b (x : Completion) : g •ₐ ((f ○ g) •ₐ x) = (f ○ g) •ₐ x := by
    rw [h,comp_apply,← comp_apply g g,j]
  have v : fixed f ∩ fixed g = fixed (f ○ g) := by
    ext x
    change f •ₐ x = x ∧ g •ₐ x = x ↔ (f ○ g) •ₐ x = x
    constructor
    · rintro ⟨u,w⟩
      rw [comp_apply,w,u]
    intro p
    exact ⟨by simpa only [p] using a x,by simpa only [p] using b x⟩
  rw [v]
  apply observe_fixed
  exact ext_app fun x => by rw [comp_apply,comp_apply f g ((f ○ g) •ₐ x),b,a]

/-- Graph retraction. Ignore the proposed second field and recompute it. -/
def graph (f : Completion) := push I f ○ hd

theorem graph_at (f x : Completion) : graph f •ₐ x = pair (hd •ₐ x) (f •ₐ (hd •ₐ x)) := by
  rw [graph,comp_apply,push_at,identity_apply]

theorem absorb (f g : Completion) : graph f ○ graph g = graph f :=
  ext_app fun x => by rw [comp_apply,graph_at,graph_at g,hd_pair,graph_at]

theorem graph_test (f : Completion) : Observes (fixed (graph f)) (C •ₐ B •ₐ graph f) :=
  observe_fixed (absorb ..)

theorem pullback (f g : Completion) :
    app hd '' (fixed (graph f) ∩ fixed (graph g)) = {x | f •ₐ x = g •ₐ x} := by
  ext x
  constructor
  · rintro ⟨y,⟨h,k⟩,rfl⟩
    have i : graph f •ₐ y = graph g •ₐ y := Eq.trans h (Eq.symm k)
    rw [graph_at,graph_at,Cut.OpenModel.pair_eq] at i
    exact i.2
  intro h
  change f •ₐ x = g •ₐ x at h
  refine ⟨pair x (f •ₐ x),⟨?_,?_⟩,hd_pair ..⟩ <;>
    simp only [fixed,Set.mem_ofPred_eq,graph_at,hd_pair,h]

end Hstar.Observation.Completion.TraceTest
