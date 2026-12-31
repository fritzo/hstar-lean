module

public import Hstar.Oracle.FixedReplay
public import Hstar.Oracle.FixedType
public import Hstar.Oracle.WorkFixedNative

/-! # Opening and closing a predicate without using extensionality -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
open Work.Signed
local notation "Y" => Term.leastFixedPoint
local notation "I" => Term.identity
local notation "K" => Term.k
namespace FixedType
open Sequent
local notation "B" => basis Delta.Plain

theorem close {U : Type} [Frame U] {r : Cell U → Cell U → Prop}
    (c : Logic r) (p q : Cell U) :
    r p q ↔ r (trivialQ U) (arrow (p.pull (basis U).hd) (q.pull (basis U).hd)).all := by
  constructor
  · intro h
    exact c.generalizeAll (c.introArrow (c.trans (c.right _ _) (c.pull h _)))
  intro h
  have i := c.atTerm h (basis U).i
  rw [arrow_pull,Cell.pull_pull,Cell.pull_pull,Shallow.Basis.plug,
    (basis U).hd_push,pull_id,pull_id] at i
  exact c.useArrow (c.trans (c.truth p) i) (c.refl _)

variable (d : core b ⊆ s)
include d

theorem solve_iff (f : Term) :
    Proves s (Work.Fixed.solve f) ↔ Proves s (claim (statement f)) := by
  rw [claim_read d]
  have c : Logic (relation s) := (reads d).logic
  refine (Reading.translate d (.eq f I) (.eq I (K ▹ (Y ▹ f)))).trans ?_
  change relation s (Cell.eq (lit f) (B).i) (Cell.eq (B).i ((B).ap (B).k (lit (Y ▹ f)))) ↔ _
  rw [close c,Cell.eq_pull,Cell.eq_pull,(B).left,(B).constant]
  rfl

def exposeSolve := one fun f => ⟨[.yes .unique f],Work.Fixed.solve f⟩

omit d in
theorem expose_ok : Certified [exposeSolve] := by
  refine certified_cons ?_ nil
  exact fun σ h => (Work.Fixed.solve_iff _).mpr h

def commute := two fun f g =>
  ⟨[.yes .unique f,.eq (g ◆ f) (f ◆ g)],.eq (g ▹ (Y ▹ f)) (Y ▹ f)⟩

omit d in
theorem in_elimination : commute ∈ Work.Fixed.native.elimination := .tail _ (.tail _ (.head _))

theorem conservative (w : wire ∈ s) (a : exposeSolve ∈ s) : Conservative s [commute] := by
  apply iff_local.mpr
  intro c i σ l x h
  obtain rfl := List.mem_singleton.mp i
  cases h with
  | reverse _ e => cases e
  | forward =>
    apply fusion (List.Subset.trans d (fun _ j => List.mem_append_left _ j))
      (List.mem_append_left _ w) (g := σ 1) (f := σ 0) (h := σ 0)
    · exact .fire (List.mem_append_left _ a) σ (fun _ k =>
        (List.mem_singleton.mp k).symm ▸ given s (.head _))
    exact given s (.tail _ (.head _))

end FixedType
end Hstar.Observation.Completion.Reflection.FirstOrder
