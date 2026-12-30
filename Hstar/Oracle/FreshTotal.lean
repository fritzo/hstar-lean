module

public import Hstar.Oracle.FreshLanguage
public import Hstar.Oracle.PredicateSpace
import Hstar.Oracle.CompletedOrder

/-! # Totality as a comparison between ranked programs

Whenever an operator reads only zeros on its data, totality at a
predicate projection is equivalent to a sequent between two queries.
That sequent mentions no projection. The operator still receives an
arbitrary predicate, with the same predicate used at every point.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow.Basis (concrete hd_pair tl_pair push_at)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

/-- Read a family of predicates at the head, with its parameter in the tail. -/
def test (p : Completion) := zeros hd (comp p tl)

theorem test_at (p x e : Completion) :
    (test p).Accepts (pair x e) ↔ app (app p e) x = BOT := by
  rw [test,zeros_at,comp_apply,tl_pair,hd_pair]

def step (d : Query) (f : Completion) := bound d (arrow (test f) (test I))

def Total (r : Query → Query → Prop) (d : Query) (f : Completion) :=
  r (step d f) (bound d (test I))

theorem step_at (d : Query) (f p : Completion) :
    (step d f).Accepts p ↔ ∀ x, d.Accepts x → app (app f p) x = BOT → app p x = BOT := by
  simp only [step,bound_at,arrow_at,test_at,identity_apply]

theorem total_at (d : Query) (f : Completion) :
    Total Implies d f ↔ ∀ p, (∀ x, d.Accepts x → app (app f p) x = BOT → app p x = BOT) →
      ∀ x, d.Accepts x → app p x = BOT := by
  simp only [Total,Implies,step_at,bound_at,test_at,identity_apply]

variable {α : Type} {X : PredicateSpace α} {d : Query} {f : Completion}

def Presents (d : Query) (X : PredicateSpace α) :=
  ∀ x, d.Accepts x ↔ x ∈ Set.range X.point

def Respects (X : PredicateSpace α) (f : Completion) :=
  ∀ p q, X.extent p = X.extent q → X.extent (app f p) = X.extent (app f q)

theorem presents_zero (h : Presents d X) (p q : Completion) :
    (∀ x, d.Accepts x → app q x = BOT → app p x = BOT) ↔ X.extent q ⊆ X.extent p := by
  constructor
  · intro sub i
    exact sub _ ((h _).mpr ⟨i,rfl⟩)
  intro sub x hx
  obtain ⟨i,rfl⟩ := (h x).mp hx
  exact @sub i

theorem presents_full (h : Presents d X) (p : Completion) :
    (∀ x, d.Accepts x → app p x = BOT) ↔ app X.pr p ≤ X.projection.base := by
  have e := (presents_zero h p BOT).trans (X.normalizes.order p BOT).symm
  simp only [bot_apply,forall_const] at e
  exact e

theorem total_iff (h : Presents d X) (a : Respects X f) :
    Total Implies d f ↔ X.projection.Total f := by
  rw [total_at,Projection.Total]
  apply forall_congr'
  intro p
  rw [presents_full h,presents_zero h,Projection.norm_at]
  change (_ → _) ↔ (app X.pr p ≤ app X.pr (app f (app X.pr p)) → _)
  rw [X.normalizes.order,show zerosOn X.point (app f (app X.pr p)) = zerosOn X.point (app f p) from
    a _ _ (X.normalizes.preserves p)]
  rfl

end Hstar.Observation.Completion.Reflection.Small
