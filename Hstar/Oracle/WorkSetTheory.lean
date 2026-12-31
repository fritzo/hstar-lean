module

public import Hstar.Oracle.WorkClassTheory
public import Hstar.Oracle.ZFCSource
import Hstar.Oracle.ClassModel
import Hstar.Oracle.ClassOpsModel

/-! # The finite graph assertion for set theory

The certified graph satisfies every standard formula instance of
separation and replacement on its sets. Syntactic translation starts
from finite class proofs. A separate conditional bridge states the
precise use that could be made of first-order completeness.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Graph
open Hstar.Membership Hstar.Membership.Classes
local notation "D" => Hstar.Membership.Proof

def setGoal (b : Bool) (p : Sentence) :=
  Proves (Founded.theory b relational) (target (Founded.assertion relational p.restrict))

theorem setModel (b : Bool) : Certified (Founded.theory b relational) := by
  obtain ⟨e,w,_,h⟩ := Domain.elementary.{0}
  exact Founded.certified_iff.mpr ⟨e,fun q i => (h q).mpr (Domain.relational_model q i),w⟩

theorem setWitness {b : Bool} (h : Certified (Founded.theory b relational)) :
    ∃ e : Nat → Nat → Prop, models e relational ∧ ZFC (belongs e) ∧ WellFounded (belongs e) := by
  obtain ⟨e,j,k⟩ := Founded.certified_iff.mp h
  exact ⟨e,j,zfc j,InvImage.wf Subtype.val k⟩

theorem setTransfer (b : Bool) (p : Sentence) :
    (D relational p.restrict → setGoal b p) ∧
    (setGoal b p → holds (belongs Domain.mem.{0}) p) := by
  have c : core b ⊆ Founded.theory b relational := fun _ j => List.mem_append_left _ j
  have m : Founded.fact relational ∈ Founded.theory b relational :=
    List.mem_append_right _ (.head _)
  refine ⟨Founded.translate c m,fun i => (restriction p _).mp ?_⟩
  let ρ : Power.Env [] := fun j => nomatch j
  have h := (Flat.Annihilator.Feedback.exactly _).mp (i.sound (setModel b)) ρ
  obtain ⟨e,_,_,hp⟩ := Domain.elementary.{0}
  have k : models e relational := fun q j => (hp q).mpr (Domain.relational_model q j)
  exact (hp p.restrict).mp ((consequence_iff ρ).mp h.2 e k)

/-- Explicit boundary between semantic and syntactic transfer. -/
theorem setGoal_of_complete (b : Bool) (p : Sentence) (h : Hstar.Membership.Valid p)
    (complete : ∀ (t : List Sentence) (q : Sentence),
      (∀ {α : Type} (r : α → α → Prop), models r t → holds r q) →
        Nonempty (D t q)) : setGoal b p :=
  (complete relational p.restrict h.relational).elim (setTransfer b p).1

theorem zfc_of_complete (b : Bool) (p : Sentence) (h : ZFC.Derivation p)
    (complete : ∀ (t : List Sentence) (q : Sentence),
      (∀ {α : Type} (r : α → α → Prop), models r t → holds r q) →
        Nonempty (D t q)) : setGoal b p :=
  setGoal_of_complete b p h.valid complete

theorem collapse_of_complete (b : Bool) (p : Sentence) (i : ZFC.Derivation p)
    (j : ZFC.Derivation (.neg p))
    (complete : ∀ (t : List Sentence) (q : Sentence),
      (∀ {α : Type} (r : α → α → Prop), models r t → holds r q) →
        Nonempty (D t q)) (x y : Term) : Proves (Founded.theory b relational) (.eq x y) := by
  have c : core b ⊆ Founded.theory b relational := fun _ k => List.mem_append_left _ k
  have m : Founded.fact relational ∈ Founded.theory b relational :=
    List.mem_append_right _ (.head _)
  obtain ⟨a⟩ := complete relational p.restrict (Hstar.Membership.Valid.relational i.valid)
  obtain ⟨d⟩ := complete relational (Formula.neg p).restrict
    (Hstar.Membership.Valid.relational j.valid)
  exact Founded.collapse c m a d x y

end Hstar.Observation.Completion.Reflection.Work.Graph
