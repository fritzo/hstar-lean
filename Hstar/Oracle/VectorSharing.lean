module

public import Hstar.Oracle.VectorCircuits
public import Hstar.Oracle.ActionFootprint

/-! # Serializing finite terms with all repeated application subterms shared -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k

open Reflection.Work.Action (parts)
variable {d : ℕ}

/-- A finite unfolding is unique even if the table admits cycles elsewhere. -/
inductive Reads (a : Net 3 d) : Wire 3 d → Term → Prop where
  | s : Reads a (.inl 0) .s
  | k : Reads a (.inl 1) .k
  | j : Reads a (.inl 2) .j
  | ap {i : Fin d} {f x : Term} : Reads a (a.1 i).1 f → Reads a (a.1 i).2 x →
      Reads a (.inr i) (f ▹ x)

theorem Reads.unique {a : Net 3 d} {i : Wire 3 d} {u t : Term} (p : Reads a i u)
    (q : Reads a i t) : u = t := by
  induction p generalizing t with
  | s => cases q; rfl
  | k => cases q; rfl
  | j => cases q; rfl
  | ap _ _ u v =>
    cases q with
    | ap x y => rw [u x, v y]

theorem serialize (t : Term) (h : (parts t).card ≤ d) :
    ∃ a : Net 3 d, Reads a a.2 t := by
  obtain ⟨idx⟩ : Nonempty (↥(parts t) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let wire : Term → Wire 3 d
    | .s => .inl 0
    | .k => .inl 1
    | .j => .inl 2
    | .app f x => if m : f ▹ x ∈ parts t then .inr (idx ⟨_,m⟩) else .inl 0
  let links : ↥(parts t) → Wire 3 d × Wire 3 d := fun u =>
    match u.val with
    | .app f x => (wire f, wire x)
    | _ => (.inl 0,.inl 0)
  let a : Net 3 d := (Function.extend idx links (fun _ => (.inl 0,.inl 0)), wire t)
  suffices ∀ u, parts u ⊆ parts t → Reads a (wire u) u from ⟨a,this t (fun _ m => m)⟩
  intro u
  induction u with
  | s => exact fun _ => .s
  | k => exact fun _ => .k
  | j => exact fun _ => .j
  | app f x ih jh =>
    intro k
    rw [parts] at k
    have m := k (Finset.mem_insert_self (f ▹ x) _)
    have e : a.1 (idx ⟨f ▹ x,m⟩) = (wire f, wire x) :=
      idx.injective.extend_apply links (fun _ => (.inl 0,.inl 0)) ⟨f ▹ x,m⟩
    have w : wire (f ▹ x) = .inr (idx ⟨f ▹ x,m⟩) := by
      simp only [wire,dite_eq_left m]
    rw [w]
    apply Reads.ap
    · rw [e]
      exact ih fun _ i => k (Finset.mem_insert_of_mem (Finset.mem_union_left _ i))
    · rw [e]
      exact jh fun _ i => k (Finset.mem_insert_of_mem (Finset.mem_union_right _ i))

open Classical in
def unpack (a : Net 3 d) : Term :=
  if h : ∃ t, Reads a a.2 t then h.choose else K

theorem packed (t : Term) (h : (parts t).card ≤ d) :
    ∃ a : Net 3 d, unpack a = t := by
  obtain ⟨a,proof⟩ := serialize t h
  refine ⟨a,?_⟩
  have v : ∃ u, Reads a a.2 u := ⟨_,proof⟩
  rw [unpack, dite_eq_left v]
  exact v.choose_spec.unique proof

end Hstar.Observation.Completion.ScottData.LeanVec
