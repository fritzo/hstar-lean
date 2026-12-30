module

public import Hstar.Oracle.WorkNativeReading
import Hstar.Oracle.WorkOrbit
import Hstar.Oracle.AuditPrograms

/-! # Conservative learning from classical proofs of native implications
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Flat
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k

variable {s : Bundle} {b : Bool}

private theorem both_iff {p q : Term → Term → Claim} (h : both p q ⊆ s) (x y : Term) :
    Proves s (p x y) ↔ Proves s (q x y) := by
  let σ := fun i : ℕ => if i = 0 then x else y
  constructor
  · exact fun d => .fire (h (.head _)) σ (fun z i => (List.mem_singleton.mp i).symm ▸ d)
  exact fun d => .fire (h (.tail _ (.head _))) σ (fun z i => (List.mem_singleton.mp i).symm ▸ d)

private theorem unary_iff {p q : Term → Claim} (h : unary p q ⊆ s) (x : Term) :
    Proves s (p x) ↔ Proves s (q x) := by
  constructor
  · exact fun d => .fire (h (.head _)) (fun _ => x) (fun z i => (List.mem_singleton.mp i).symm ▸ d)
  exact fun d => .fire (h (.tail _ (.head _))) (fun _ => x) (fun z i =>
    (List.mem_singleton.mp i).symm ▸ d)

private theorem reverse_iff {p q : Term → Claim} (h : unary p q ⊆ s) {x : Term} {a b : Claim}
    (u : Opposite (p x) a) (v : Opposite (q x) b) : Proves s a ↔ Proves s b :=
  ⟨fun d => .contra (h (.tail _ (.head _))) (fun _ => x) v u (.head _) d
    (fun _ e n => (n (List.mem_singleton.mp e)).elim),
   fun d => .contra (h (.head _)) (fun _ => x) u v (.head _) d
    (fun _ e n => (n (List.mem_singleton.mp e)).elim)⟩

private theorem quote_eq (h : core b ⊆ s) (x y : Term) :
    Proves s (.eq x y) ↔ Proves s (.eq (K ▹ x) (K ▹ y)) := by
  have k (z : Term) : Proves s (.eq (K ▹ z ▹ K) z) := by
    apply equations h
    apply Delta.red.beta
    rw [Audit.act,Audit.act,Algebra.k_apply]
  exact ⟨fun d => .ap (.refl _) d,fun d => .trans (.symm (k x)) (.trans (.ap d (.refl _)) (k y))⟩

theorem interprets (h : core b ⊆ s) (j : bridges ⊆ s) {p : Claim} (u : Supported p) :
    reading.Interprets s p := by
  have l : lifted ⊆ s := fun _ i => j (List.mem_append_left _ (List.mem_append_left _ i))
  have n : rejected ⊆ s := fun _ i => j (List.mem_append_left _ (List.mem_append_right _ i))
  have a : strictPair ⊆ s := fun _ i => j (List.mem_append_right _ (List.mem_append_left _ i))
  have c : closurePair ⊆ s := fun _ i => j (List.mem_append_right _ (List.mem_append_right _ i))
  cases p with
  | eq x y => exact (quote_eq h x y).trans (equality_exchange h _ _).symm
  | le x y => exact (both_iff l x y).symm
  | nle x y => exact (both_iff n x y).symm
  | yes k x =>
    rcases u with rfl|rfl
    · exact (unary_iff a x).trans (both_iff l _ _).symm
    exact (unary_iff c x).trans (both_iff l _ _).symm
  | no k x =>
    rcases u with rfl|rfl
    · exact (reverse_iff a (x := x) .yes .le).trans (both_iff n _ _).symm
    exact (reverse_iff c (x := x) .yes .le).trans (both_iff n _ _).symm

theorem linked (h : core b ⊆ s) (j : bridges ⊆ s) {p : Claim} (u : Supported p) :
    reading.Linked s p := by
  intro t i a e
  apply interprets (List.Subset.trans h i) (List.Subset.trans j i)
  rcases e with rfl|e
  · exact u
  cases e <;> exact u

def Fragment (r : Rule) := Supported r.output ∧ ∀ p ∈ r.inputs, Supported p

theorem compile (h : core b ⊆ s) (j : bridges ⊆ s) {w : Bundle}
    (u : ∀ c ∈ w, ∀ σ, Fragment (c σ))
    (e : ∀ c ∈ w, ∀ σ, Proves s (reading.statement (c σ))) : Conservative s w := by
  refine Reading.conserve (m := reading) h ?_
  intro c k σ
  have f := u c k σ
  exact ⟨e _ k σ,linked h j f.1,fun p d => linked h j (f.2 p d)⟩

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
