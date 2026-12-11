module

public import Hstar.Oracle.QLess

/-!
# Induction principle for the comparison table

The table is the intersection of all sets of queries closed under the
one-round rule. The rule itself checks each observation of the left side
using a finite subtable and a successful observation of the right side.
-/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation Observation.Behavior

/-- A query follows from a table when each observation of its pure left
side is covered by a finite witness from that table. -/
def Follows (R : Table) (p : Term × Term) : Prop :=
  ∀ args : List Code, args ∈ (Algebra.denote p.1 : Behavior).traces →
    ∃ F : Finset (Term × Term), (↑F : Set (Term × Term)) ⊆ R ∧
      args ∈ (app (Algebra.denote p.2) (oracle F)).traces

theorem mem_step_iff_follows (R : Table) (p : Term × Term) : p ∈ step R ↔ Follows R p := by
  change Completion.embed (Algebra.denote p.1) ≤ sem R p.2 ↔ _
  constructor
  · intro h args ha
    obtain ⟨F, hF⟩ := (Completion.mem_iSup _ _).mp (h ha)
    exact ⟨F.1, F.2, hF⟩
  · intro h args ha
    obtain ⟨F, hF, htrace⟩ := h args ha
    exact (Completion.mem_iSup _ _).mpr ⟨⟨F, hF⟩, htrace⟩

theorem qlessTable_le_of_follows_closed {R : Table}
    (h : ∀ p, Follows R p → p ∈ R) : qlessTable ⊆ R :=
  step.lfp_le fun p hp => h p ((mem_step_iff_follows R p).mp hp)

/-- Membership in the least table is a universal statement over sets of
queries, with a finite-witness closure condition on each set. -/
theorem mem_qlessTable_iff_forall_follows_closed (p : Term × Term) : p ∈ qlessTable ↔
    ∀ R : Table, (∀ q, Follows R q → q ∈ R) → p ∈ R := by
  constructor
  · intro hp R hR
    exact qlessTable_le_of_follows_closed hR hp
  · intro h
    apply h qlessTable
    rintro ⟨a, m⟩ hm
    exact (mem_qlessTable a m).mpr ((mem_step_iff_follows _ _).mpr hm)

/-- A uniform coding of a predecessor relation by the one-round rule
reduces accessibility to membership in the least table. The coding must
work at every table, including prefixed tables larger than the least one. -/
theorem mem_qlessTable_iff_acc {α : Type} (child : α → α → Prop) (query : α → Term × Term)
    (hstep : ∀ R n, query n ∈ step R ↔ ∀ m, child m n → query m ∈ R) (n : α) :
    query n ∈ qlessTable ↔ Acc child n := by
  constructor
  · intro h
    let R : Table := {p | ∀ i, query i = p → Acc child i}
    have hR : step R ≤ R := by
      intro p hp i hi
      subst p
      exact Acc.intro i fun j hj => ((hstep R i).mp hp j hj) j rfl
    exact (step.lfp_le hR h) n rfl
  · intro h
    induction h with
    | intro n _ ih =>
        have h : query n ∈ step qlessTable := (hstep qlessTable n).mpr ih
        rwa [show step qlessTable = qlessTable from OrderHom.map_lfp step] at h

end Hstar.QLess
