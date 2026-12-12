module

public import Hstar.Oracle.CodeIndex
import Hstar.Oracle.SemisetLearning

/-! # Fair processing of finite inference rules and E-class merges -/

@[expose] public section

namespace Hstar.Forward

/-- A ground rule instance has finitely many premises and one conclusion. -/
abbrev Rules (α : Type) := Finset α → α → Prop

variable {α : Type} {rules : Rules α} {axioms facts : Nat → Set α}

/-- Derivability allows finite proofs only. -/
inductive Derives (rules : Rules α) (base : Set α) : α → Prop
  | given {p} : p ∈ base → Derives rules base p
  | infer {F p} : rules F p → (∀ q ∈ F, Derives rules base q) → Derives rules base p

theorem Derives.sound {base model : Set α} {p : α} (d : Derives rules base p)
    (h : base ⊆ model) (closed : ∀ F q, rules F q → (∀ r ∈ F, r ∈ model) → q ∈ model) :
    p ∈ model := by
  induction d with
  | given hp => exact h hp
  | infer hr _ ih => exact closed _ _ hr ih

theorem Derives.mono {base more : Set α} {p : α} (d : Derives rules base p)
    (h : base ⊆ more) : Derives rules more p :=
  d.sound (model := {q | Derives rules more q}) (fun _ hp => .given (h hp))
    (fun _ _ => Derives.infer)

/-- Every particular consequence is available from one stage of axioms. -/
theorem derives_iUnion (hm : Monotone axioms) (p : α) :
    Derives rules (⋃ n, axioms n) p ↔ ∃ n, Derives rules (axioms n) p := by
  constructor
  · intro d
    induction d with
    | given hp =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      exact ⟨n, .given hn⟩
    | @infer F p hr _ ih =>
      obtain ⟨n, hn⟩ := finite_stage
        (R := fun n => {q | Derives rules (axioms n) q})
        (fun _ _ hij _ d => Derives.mono d (hm hij)) F ih
      exact ⟨n, .infer hr hn⟩
  · rintro ⟨n, d⟩
    exact d.mono (Set.subset_iUnion axioms n)

/-- Axioms may be delayed. Every enabled instance eventually fires. -/
structure Fair (rules : Rules α) (axioms facts : Nat → Set α) : Prop where
  keep : Monotone facts
  insert : ∀ n p, p ∈ axioms n → ∃ m ≥ n, p ∈ facts m
  fire : ∀ n F p, rules F p → (∀ q ∈ F, q ∈ facts n) → ∃ m ≥ n, p ∈ facts m

theorem Fair.eventually (h : Fair rules axioms facts) {p : α}
    (d : Derives rules (⋃ n, axioms n) p) : ∃ n, p ∈ facts n := by
  induction d with
  | given hp =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    obtain ⟨m, _, hm⟩ := h.insert n _ hn
    exact ⟨m, hm⟩
  | @infer F p hr _ ih =>
    obtain ⟨n, hn⟩ := finite_stage h.keep F ih
    obtain ⟨m, _, hm⟩ := h.fire n F p hr hn
    exact ⟨m, hm⟩

end Hstar.Forward

namespace Hstar.Semiset.Index

open Forward Observation

/-- Equality witnessed by lookup. A reflexive fact witnesses insertion. -/
def known {β : Type} (g : Index β) : Set (Term × Term) :=
  {p | ∃ i, g.lookup p.1 = some i ∧ g.lookup p.2 = some i}

theorem known_mono {β γ : Type} {g : Index β} {g' : Index γ} {m : β → γ}
    (h : g.Extends g' m) : g.known ⊆ g'.known := by
  rintro p ⟨i, hi, hj⟩
  exact ⟨m i, h hi, h hj⟩

/-- Only derivability of equalities involving the seed is needed.
The identifiers can change at every stage. -/
theorem fair_limit {β : Type} (g : Nat → Index β) (key : Nat → β) (t : Term)
    (seed : ∀ n, (g n).lookup t = some (key n))
    {rules : Rules (Term × Term)} {axioms : Nat → Set (Term × Term)}
    (fair : Fair rules axioms (fun n => (g n).known))
    (complete : ∀ u, (Algebra.denote u : Behavior) = Algebra.denote t →
      Derives rules (⋃ n, axioms n) (t, u)) :
    (⨆ n, (g n).view (key n)) = name (Algebra.denote t) := by
  refine (limit_iff g key _ fun n => ((g n).sound (seed n)).symm).mpr fun u hu => ?_
  obtain ⟨n, i, hi, hj⟩ := fair.eventually (complete u hu)
  exact ⟨n, hj.trans (hi.symm.trans (seed n))⟩

end Hstar.Semiset.Index
