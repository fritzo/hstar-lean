module

public import Hstar.Oracle.ProjectiveStreams
import Hstar.Oracle.StreamAnalytic
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.CompletedOrder

/-! # Strictness by self-application

No judgment on all completed values admits its own complement by program
substitution. For streams, a real can specify an arbitrary completed
program. The guarded diagonal separates each successive projective level.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open PartrecCompiler (num)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "G" => embed natGuard

namespace Reflection

/-- The diagonal uses only composition, substitution and identity. -/
theorem no_negator (P : Completion → Prop) :
    ¬ ∃ f, ∀ x, (¬ P x) ↔ P (app f x) := by
  rintro ⟨f,h⟩
  let d := comp f (app (app S I) I)
  have e : app d d = app f (app d d) := by
    refine (comp_apply f (app (app S I) I) d).trans ?_
    rw [subs_apply, identity_apply]
  have bad := h (app d d)
  rw [← e] at bad
  exact not_iff_self bad

/-- The same constant formation program separates every two adjacent
levels, even against reductions with arbitrary completed parameters. -/
theorem strict (n : ℕ) :
    Defines (n + 1) (fun x => ¬ Holds n x) ∧ ¬ Defines n (fun x => ¬ Holds n x) := by
  refine ⟨⟨K, fun x => ?_⟩, no_negator _⟩
  simp only [Holds, k_apply, forall_const]

theorem no_lowering {n m : ℕ} (lt : n < m) : ¬ Defines n (Holds m) := by
  intro h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt lt))
  have h' := h.weaken (Nat.le_of_lt_succ lt)
  exact (strict k).2 ((h'.precomp K).congr fun x => by simp only [Holds, k_apply, forall_const])

end Reflection

namespace StreamOrder
open Reflection

local notation "letters" => (fun i => embed (num i))

theorem AtLevel.raise {α : Type} {a : α → Completion} {P : Set (ℕ → α)}
    {n : ℕ} (h : AtLevel a n P) : AtLevel a (n + 1) P := by
  obtain ⟨e,he⟩ := h
  have d : Defines (n + 1) (fun x => Holds (n + 1) (app e x)) := ⟨e, fun _ => Iff.rfl⟩
  obtain ⟨f,hf⟩ := d.raise
  exact ⟨f,fun s x hx => (he s x hx).trans (hf x)⟩

/-- A real names a program, which is run on that very real. Normalizing
the input on numerals makes the diagonal independent of the spelling. -/
theorem diagonal (n : ℕ) :
    ∃ P : Set (ℕ → ℕ), AtLevel letters (n + 1) P ∧ ¬ AtLevel letters n P := by
  obtain ⟨d,read,onto,decode⟩ := witness_decoder
  let norm := fun s => app G (table letters s)
  let P := {s | ¬ Holds (n + 1) (app (read s) (norm s))}
  refine ⟨P, ⟨comp K (app (app S d) G), fun s x hx => ?_⟩, ?_⟩
  · have e : app G x = norm s := (guard_eq _ _).mpr fun i =>
      (hx i).trans (names_table letters s i).symm
    rw [comp_apply, subs_apply, decode _ _ hx, e, Holds]
    simp only [k_apply, forall_const]
    rfl
  rintro ⟨f,hf⟩
  obtain ⟨s,rfl⟩ := onto f
  have h : Names letters s (norm s) := fun i => (natGuard_num _ i).trans (names_table letters s i)
  exact not_iff_self (hf s _ h)

theorem universal_strict (n : ℕ) :
    (∀ P : Set (ℕ → ℕ), Universal n P → Universal (n + 1) P) ∧
      ∃ P : Set (ℕ → ℕ), Universal (n + 1) P ∧ ¬ Universal n P := by
  simp only [← atLevel_iff num_separated]
  exact ⟨fun _ h => h.raise, diagonal n⟩

end StreamOrder
end Hstar.Observation.Completion
