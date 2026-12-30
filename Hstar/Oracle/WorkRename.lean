module

public import Hstar.Oracle.WorkSplice
import Hstar.Oracle.FoldPairModel
public import Hstar.Oracle.WorkAdmit

/-! # Choosing names independently preserves arithmetic with arbitrary signed extensions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Alias
open Hstar.Algebra Flat UnaryHorn
open Delta (code red)
local infixl:70 " ▹ " => Term.app
local notation "E" => Expr ℕ
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
open Power (Ctx Env)

theorem rows_ok (a : Mixed.Rule → Policy) (b : Bool) : Certified (rows a b) := by
  intro c i σ hs
  obtain ⟨k,j,rfl⟩ := List.mem_map.mp i
  have t : raw k ∈ core b := by
    rw [unpack]
    exact List.mem_append_right _ (List.mem_map_of_mem j)
  apply (inline _ _ _).mpr
  apply core_certified b _ t σ
  apply List.forall_iff_forall_mem.mpr
  intro q h
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  exact (inline (a k) σ p).mp (List.forall_iff_forall_mem.mp hs _ (List.mem_map_of_mem m))

theorem certified (a : Mixed.Rule → Policy) (b : Bool) : Certified (theory a b) := by
  have t := core_certified b
  rw [unpack] at t
  exact (t.sub (fun _ i => List.mem_append_left _ i)).append (rows_ok a b)

theorem fire {s : Bundle} {a : Mixed.Rule → Policy} {b : Bool} (d : theory a b ⊆ s)
    (c : Mixed.Rule) (i : c ∈ FoldPair.vanish b) (σ : ℕ → Term) : Fires s (raw c σ) := by
  intro hs
  by_cases j : c ∈ Leibniz.extend []
  · have u : raw c ∈ background := List.mem_map_of_mem j
    exact Proves.fire (d (List.mem_append_left _ u)) σ (List.forall_iff_forall_mem.mp hs)
  have k : c ∈ list b := by
    simp only [list,FoldPair.vanish,Leibniz.extend,List.map_nil,List.mem_append,
      List.mem_nil_iff,List.mem_cons] at *
    tauto
  have h : background ⊆ s := fun _ u => d (List.mem_append_left _ u)
  have w : row (a c) c ∈ rows a b := List.mem_map_of_mem k
  apply (exchange h (a c) σ c.output).mp
  apply Proves.fire (d (List.mem_append_right _ w)) σ
  intro q l
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp l
  exact (exchange h (a c) σ p).mpr (List.forall_iff_forall_mem.mp hs _ (List.mem_map_of_mem m))

theorem replay {s : Bundle} {l : List Mixed.Rule} (i : ∀ c ∈ l, ∀ σ, Fires s (raw c σ)) {f : Mixed.Fact}
    (d : Mixed.Derives l f) : Proves s (inject f) := by
  induction d with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h j => exact .trans h j
  | ap _ _ h j => exact .ap h j
  | convert _ _ h j => exact .yes h j
  | @fire c m σ _ h =>
    apply i c m σ
    apply List.forall_iff_forall_mem.mpr
    intro p l
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp l
    exact h a j


theorem arithmetic {s : Bundle} {a : Mixed.Rule → Policy} {b : Bool} (d : theory a b ⊆ s)
    (m : Certified s) {Γ : Ctx} (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Proves s (target q)) ∧
    (Proves s (target q) → ∀ ρ : Env Γ, q.trueAt ρ) :=
  ⟨fun i => replay (fire d) ((FoldPair.vanish_arithmetic b q).1 i),
    fun i => (Annihilator.Feedback.exactly q).mp (i.sound m)⟩

end Alias

end Hstar.Observation.Completion.Reflection.Work
