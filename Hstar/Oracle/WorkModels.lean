module

public import Hstar.Oracle.MembershipModels
public import Hstar.Oracle.WorkAdmit
import Hstar.Oracle.WorkRelative

/-! # A countable model assumption as one extra proof fact

The existence assertion is shared by every derivation from a fixed finite
theory. Guarded universal validity needs no new rules. Inconsistency of
the theory forces collapse of program equality once existence is asserted.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Graph
open Hstar.Membership
open Power.Base (sets)
local notation "F" => Power.Source.Formula
local notation "P" => Power.Source.Proof
variable {t : List Sentence} {p : Sentence} {s : Bundle} {b : Bool}

def fact (t : List Sentence) := assume (target (existsGraph t))
def theory (b : Bool) (t : List Sentence) := core b ++ [fact t]
def assertion (t : List Sentence) (p : Sentence) : F [] :=
  .and (existsGraph t) (consequence t p)

private def blank : Power.Env [] := fun i => nomatch i

theorem certified_iff : Certified (theory b t) ↔ ∃ e : Nat → Nat → Prop, models e t := by
  have u : Certified [fact t] ↔ ∃ e : Nat → Nat → Prop, models e t := by
    change Certified (Relative.facts [existsGraph t]) ↔ _
    rw [Relative.certified_iff]
    refine ⟨fun h => (exists_iff blank).mp (h _ (.head _) blank),?_⟩
    intro h a m ρ
    obtain rfl := List.mem_singleton.mp m
    exact (exists_iff ρ).mpr h
  refine ⟨fun h => u.mp (h.sub ?_),fun h => (core_certified b).append (u.mpr h)⟩
  exact fun _ i => List.mem_append_right _ i

theorem guarded (c : core b ⊆ s) (d : Hstar.Membership.Proof t p) :
    Proves s (target (consequence t p)) :=
  Relative.transfer c d.universal (fun _ m => nomatch m)

theorem valid (c : Certified s) (i : Proves s (target (consequence t p))) :
    ∀ e : Nat → Nat → Prop, models e t → holds e p :=
  (consequence_iff blank).mp ((Flat.Annihilator.Feedback.exactly _).mp (i.sound c) blank)

theorem witness (m : fact t ∈ s) : Proves s (target (existsGraph t)) :=
  .fire m (fun _ => .k) (fun _ e => nomatch e)

variable (c : core b ⊆ s) (m : Proves s (target (existsGraph t)))
include c m

theorem withGraph {q : F []} (d : P [existsGraph t] q) : Proves s (target q) := by
  apply Relative.transfer c d
  intro a k
  obtain rfl := List.mem_singleton.mp k
  exact m

/-- A nonvacuous conclusion, explicitly retaining existence. -/
theorem translate (d : Hstar.Membership.Proof t p) : Proves s (target (assertion t p)) :=
  withGraph c m (.andI .hyp (.weak d.universal))

theorem exportTo {q : F []} (d : Hstar.Membership.Proof t p)
    (k : P [guard t, p.render] (q.shift sets)) : Proves s (target q) :=
  withGraph c m (d.exportTo k)

theorem collapse (i : Hstar.Membership.Proof t p) (j : Hstar.Membership.Proof t (.neg p)) (x y : Term) :
    Proves s (.eq x y) := by
  have u (q : F []) : Proves s (target q) := by
    apply exportTo c m (.andI i j)
    exact .negE (.andL (.weak .hyp)) (.andR (.weak .hyp))
  exact Relative.collapse c (u (.eq .zero .zero)) (u _) x y

end Hstar.Observation.Completion.Reflection.Work.Graph
