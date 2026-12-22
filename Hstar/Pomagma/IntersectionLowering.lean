module

public import Hstar.Pomagma.ObservationBounds
public import Hstar.Pomagma.IntersectionPower
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedOrder
import Hstar.Pomagma.CompletedClosureTable

/-! # Proof-directed lowering of higher-order intersections -/

@[expose] public section

namespace Hstar.Pomagma.Completed.Lowering

open Observation Completion

local notation "P" => embed (Algebra.denote Term.intersection)

theorem Certified.rounds_eq {c : Completion} {k n : Nat} (hc : Certified c k n)
    (f : Completion) : rounds c f n = app (app P c) f := by
  classical
  obtain ⟨α, t, p, ht, hp⟩ := hc.order
  have he : app (app P c) f = rounds c f t.card := by
    apply intersection_of_table hc.finite.1 f t (fun u => t.filter (p u))
      (fun _ => Finset.filter_subset _ _)
    intro u hu v hv
    rw [hp u hu v hv]
    simp only [Finset.subset_iff, Finset.mem_filter]
    exact ⟨fun h _ hx => ⟨hx.1, h _ hx.1 hx.2⟩, fun h _ h₁ h₂ => (h ⟨h₁, h₂⟩).2⟩
  have hcl := hc.finite.1
  clear hp hc
  induction n, ht using Nat.le_induction with
  | base => exact he.symm
  | succ i _ ih =>
    apply ext_app
    intro x
    rw [rounds_succ, ih, intersection_apply]
    have hm := map_closure_le (c ⊔ f) x
    rw [sup_app, sup_le_iff] at hm
    rw [sup_eq_left.mpr hm.2]
    exact (hm.1).antisymm (extensive hcl _)

theorem Certified.kernel_eq {c : Completion} {k n : Nat} (hc : Certified c k n) :
    app (sem (kernel n)) c = app P c := by
  apply ext_app
  intro f
  rw [kernel_apply, hc.rounds_eq]

private theorem swap (c d : Completion) : app (app P c) d = app (app P d) c := by
  rw [intersection_apply, intersection_apply, sup_comm]

theorem Certified.both {c d : Completion} {k n l m : Nat}
    (hc : Certified c k n) (hd : Certified d l m) :
    Certified (app (app P c) d) (min k l) (min n m) := by
  have h := hc.meet d
  have g := hd.meet c
  rw [swap] at g
  refine ⟨h.finite, le_min h.size g.size, ?_⟩
  rcases le_total n m with he | he
  · rw [min_eq_left he]
    exact h.order
  · rw [min_eq_right he]
    exact g.order

/-- A closed fragment with proof-carrying leaves. The second operand of
meet may be any SKJ program. Both lowers two certified subtrees. -/
inductive Plan where
  | atom (t : Term) (outputs tests : Nat) (proof : Certified (sem t) outputs tests)
  | arr (domain result : Plan)
  | curry (base : Plan)
  | meet (base : Plan) (rhs : Term)
  | both (left right : Plan)

namespace Plan

/-- Upper bound on the number of distinct outputs. -/
def outputs : Plan → Nat
  | .atom _ k _ _ => k
  | .arr a b => b.outputs ^ a.outputs
  | .curry a => 2 ^ (a.outputs - 1)
  | .meet a _ => a.outputs
  | .both a b => min a.outputs b.outputs

/-- Keep this separate from outputs to avoid evaluating unused powers. -/
def tests : Plan → Nat
  | .atom _ _ n _ => n
  | .arr a b => a.outputs * b.tests
  | .curry a => a.outputs - 1
  | .meet a _ => a.tests
  | .both a b => min a.tests b.tests

def source : Plan → Term
  | .atom t _ _ _ => t
  | .arr a b => .app (.app .typeArrow a.source) b.source
  | .curry a => .app .intersection a.source
  | .meet a f => .app (.app .intersection a.source) f
  | .both a b => .app (.app .intersection a.source) b.source

def lower : Plan → Term
  | .atom t _ _ _ => t
  | .arr a b => .app (.app .typeArrow a.lower) b.lower
  | .curry a => .app (kernel a.tests) a.lower
  | .meet a f => .app (.app (kernel a.tests) a.lower) f
  | .both a b =>
    if a.tests ≤ b.tests then .app (.app (kernel a.tests) a.lower) b.lower
    else .app (.app (kernel b.tests) b.lower) a.lower

theorem certified (p : Plan) : Certified (sem p.source) p.outputs p.tests := by
  induction p with
  | atom _ _ _ h => exact h
  | arr a b ha hb =>
    rw [source, sem_app, sem_app]
    exact ha.arr hb
  | curry a ha =>
    rw [source, sem_app]
    exact ha.curry
  | meet a f ha =>
    rw [source, sem_app, sem_app]
    exact ha.meet _
  | both a b ha hb =>
    rw [source, sem_app, sem_app]
    exact ha.both hb

theorem correct (p : Plan) : sem p.lower = sem p.source := by
  induction p with
  | atom => rfl
  | arr a b ha hb => rw [source, lower, sem_app, sem_app, sem_app, sem_app, ha, hb]
  | curry a ha =>
    rw [source, lower, sem_app, sem_app, ha]
    exact a.certified.kernel_eq
  | meet a f ha =>
    rw [source, lower, sem_app, sem_app, sem_app, sem_app, ha, a.certified.kernel_eq]
    rfl
  | both a b ha hb =>
    rw [source, lower]
    split
    · rw [sem_app, sem_app, sem_app, sem_app, ha, hb, a.certified.kernel_eq]
      rfl
    · rw [sem_app, sem_app, sem_app, sem_app, ha, hb, b.certified.kernel_eq]
      exact swap _ _

theorem denote_lower (p : Plan) :
    (Algebra.denote p.lower : Behavior) = Algebra.denote p.source :=
  (embed_eq _ _).mp p.correct

end Plan

end Hstar.Pomagma.Completed.Lowering
