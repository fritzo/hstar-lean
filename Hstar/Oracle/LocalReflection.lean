module

public import Hstar.Oracle.TablePrograms
public import Mathlib.Data.Set.Countable
import Hstar.Oracle.CountablePrograms

/-! # Reflection by retaining witnesses

Every failed exclusion has a counterexample. Keeping one such input
per failure suffices for exact evaluation with restricted quantifiers.
There is a countable collection with this property at every finite rank.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow.Basis (concrete)
local notation "BOT" => embed (⊥ : Behavior)

def Internal (M : Completion → Prop) : ℕ → Completion → Prop
  | 0, e => app concrete.hd e = app concrete.tl e
  | n+1, e => ∀ x, M x → ¬ Internal M n (app e x)

/-- Retain a counterexample to each false exclusion with parameter in M. -/
def ReflectsAt (M : Completion → Prop) (n : ℕ) :=
  ∀ e, M e → (∃ x, Holds n (app e x)) → ∃ x, M x ∧ Holds n (app e x)

def AccurateAt (M : Completion → Prop) (n : ℕ) :=
  ∀ e, M e → (Internal M n e ↔ Holds n e)

variable {M : Completion → Prop} {n : ℕ}

theorem accurate_step (m : ClosedPrograms M) (a : AccurateAt M n) :
    AccurateAt M (n+1) ↔ ReflectsAt M n := by
  constructor
  · rintro b e me ⟨x,hx⟩
    by_contra bad
    have hi : Internal M (n+1) e := by
      rw [Internal]
      exact fun y my hy => bad ⟨y,my,(a _ (m.ap me my)).mp hy⟩
    exact (holds_step _ _).mp ((b _ me).mp hi) x hx
  intro r e me
  rw [Internal, holds_step]
  constructor
  · intro hi x hx
    obtain ⟨y,my,hy⟩ := r _ me ⟨x,hx⟩
    exact hi y my ((a _ (m.ap me my)).mpr hy)
  exact fun h x mx hx => h x ((a _ (m.ap me mx)).mp hx)

theorem accurate_iff (m : ClosedPrograms M) :
    (∀ i, AccurateAt M i) ↔ ∀ i, ReflectsAt M i := by
  refine ⟨fun a i => (accurate_step m (a i)).mp (a (i+1)),?_⟩
  intro r i
  induction i with
  | zero => exact fun _ _ => Iff.rfl
  | succ i ih => exact (accurate_step m ih).mpr (r i)

theorem small_reflecting (a : ℕ → Completion) :
    ∃ M : Set Completion, M.Countable ∧ ClosedPrograms M ∧ (∀ i, M (a i)) ∧
      ∀ n, AccurateAt M n := by
  classical
  have pick (n : ℕ) (e : Completion) :
      ∃ y, (∃ x, Holds n (app e x)) → Holds n (app e y) := by
    by_cases h : ∃ x, Holds n (app e x)
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ => hy⟩
    exact ⟨BOT,fun e => (h e).elim⟩
  choose f hf using pick
  obtain ⟨M,hc,m,ma,mf⟩ := countable_closure a f
  exact ⟨M,hc,m,ma,(accurate_iff m).mpr fun n e me h => ⟨_,mf n e me,hf n e h⟩⟩

end Hstar.Observation.Completion.Reflection
