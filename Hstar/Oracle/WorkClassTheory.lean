module

public import Hstar.Oracle.MembershipWellFounded
public import Hstar.Oracle.ClassDomain
public import Hstar.Oracle.WorkAdmit
import Hstar.Oracle.ClassModel
import Hstar.Oracle.WorkModels
import Hstar.Oracle.WorkRelative

/-! # Reflection through one well-founded graph of classes

One ground assertion suffices for the finite first-order class axioms
including choice. A guarded conclusion in the Horn theory implies the
original sentence about classes of sets in the lowest Lean universe.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Graph
open Hstar.Membership
open Power.Base (sets)
local notation "D" => Hstar.Membership.Proof
local notation "F" => Power.Source.Formula
local notation "P" => Power.Source.Proof

namespace Founded
variable {t : List Sentence} {p : Sentence} {s : Bundle} {b : Bool}

def fact (t : List Sentence) := assume (target (founded t))
def theory (b : Bool) (t : List Sentence) := core b ++ [fact t]
def assertion (t : List Sentence) (p : Sentence) : F [] :=
  .and (founded t) (consequence t p)

theorem certified_iff : Certified (theory b t) ↔
    ∃ e : Nat → Nat → Prop, models e t ∧ WellFounded e := by
  have u : Certified [fact t] ↔ ∃ e : Nat → Nat → Prop, models e t ∧ WellFounded e := by
    change Certified (Relative.facts [founded t]) ↔ _
    rw [Relative.certified_iff]
    let ρ : Power.Env [] := fun i => nomatch i
    refine ⟨fun h => (founded_iff ρ).mp (h _ (.head _) ρ),?_⟩
    intro h a m σ
    obtain rfl := List.mem_singleton.mp m
    exact (founded_iff σ).mpr h
  refine ⟨fun h => u.mp (h.sub ?_),fun h => (core_certified b).append (u.mpr h)⟩
  exact fun _ i => List.mem_append_right _ i

variable (c : core b ⊆ s) (m : fact t ∈ s)
include c m

theorem useFact {q : F []} (d : P [founded t] q) : Proves s (target q) := by
  apply Relative.transfer c d
  intro a k
  obtain rfl := List.mem_singleton.mp k
  exact .fire m (fun _ => .k) (fun _ e => nomatch e)

theorem translate (d : D t p) : Proves s (target (assertion t p)) :=
  useFact c m (.andI .hyp (.weak d.universal))

theorem exportTo {q : F []} (d : D t p)
    (k : P [induction, guard t, p.render] (q.shift sets)) : Proves s (target q) :=
  useFact c m (d.exportFounded k)

theorem collapse (i : D t p) (j : D t (.neg p)) (x y : Term) : Proves s (.eq x y) :=
  Graph.collapse c (useFact c m (forget t)) i j x y

end Founded

open Hstar.Membership.Classes

theorem classModel (b : Bool) : Certified (Founded.theory b withChoice) := by
  obtain ⟨e,w,h,_⟩ := Domain.elementary.{0}
  exact Founded.certified_iff.mpr ⟨e,h,w⟩

theorem classTransfer (b : Bool) (p : Sentence) :
    let goal := Proves (Founded.theory b withChoice) (target (Founded.assertion withChoice p))
    (D withChoice p → goal) ∧ (goal → holds Domain.mem.{0} p) := by
  have c : core b ⊆ Founded.theory b withChoice := fun _ j => List.mem_append_left _ j
  have m : Founded.fact withChoice ∈ Founded.theory b withChoice :=
    List.mem_append_right _ (.head _)
  refine ⟨Founded.translate c m,fun i => ?_⟩
  let ρ : Power.Env [] := fun j => nomatch j
  have h := (Flat.Annihilator.Feedback.exactly _).mp (i.sound (classModel b)) ρ
  obtain ⟨e,_,k,hp⟩ := Domain.elementary.{0}
  exact (hp p).mp ((consequence_iff ρ).mp h.2 e k)

end Hstar.Observation.Completion.Reflection.Work.Graph
