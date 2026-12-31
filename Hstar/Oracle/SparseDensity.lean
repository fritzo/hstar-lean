module

public import Hstar.Oracle.SparseBound

/-! # Storage bounds after enforcing partner uniqueness

The bound only needs one functional dependency, even when the carrier
is an arbitrary finite collection of identifiers. It concerns positive
entries after merging, independently of inference cost.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Dependent.Sparse

theorem sparse {α : Type} (carrier : Finset α) (entries : Finset (α × α))
    (registered : ∀ z ∈ entries, z.1 ∈ carrier)
    (functional : ∀ {x y y'}, (x, y) ∈ entries → (x, y') ∈ entries → y = y') :
    entries.card ≤ carrier.card := by
  apply Finset.card_le_card_of_injOn Prod.fst registered
  rintro ⟨x,y⟩ a ⟨z,w⟩ b (rfl : x = z)
  exact Prod.ext rfl (functional a b)

theorem two_percent {n m : ℕ} (i : m ≤ n) (h : 50 < n) : 50 * m < n * n :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 50 i) (Nat.mul_lt_mul_of_pos_right h (by omega))

theorem table (r : Completion → Completion → Prop) (t : Finset Completion)
    (w : Finset (Completion × Completion)) (k : ∀ z ∈ w, z.1 ∈ t ∧ r z.1 z.2)
    (u : r = Adj ∨ r = Names) : w.card ≤ t.card := by
  apply sparse t w (fun z i => (k z i).1)
  intro x y y' i j
  rcases u with rfl|rfl
  · exact Adj.right (k _ i).2 (k _ j).2
  exact Names.right (k _ i).2 (k _ j).2

end Hstar.Observation.Completion.Dependent.Sparse
