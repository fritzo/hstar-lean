module

public import Hstar.Oracle.RelativeCollection
public import Mathlib.Data.Set.Countable
import Hstar.Oracle.Profile
import Hstar.Oracle.ComplementExistence
import Mathlib.Tactic.DeriveCountable

/-! # Countable collections of programs with external choices

A countable list of operations of one argument can be closed under
externally. No program computing any of these operations is required.
Every such collection misses a subset of any decoded infinite orbit.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
local notation "BOT" => embed (⊥ : Behavior)

private inductive Recipe where
  | finite (i : ℕ)
  | param (i : ℕ)
  | ap (x y : Recipe)
  | choose (i : ℕ) (x : Recipe)
  deriving Countable

private def Recipe.value (a : ℕ → Completion) (f : ℕ → Completion → Completion) :
    Recipe → Completion
  | .finite i => embed (Profile.val i)
  | .param i => a i
  | .ap x y => app (value a f x) (value a f y)
  | .choose i x => f i (value a f x)

theorem countable_closure (a : ℕ → Completion) (f : ℕ → Completion → Completion) :
    ∃ M : Set Completion, M.Countable ∧ ClosedPrograms M ∧ (∀ i, M (a i)) ∧
      ∀ i x, M x → M (f i x) := by
  refine ⟨Set.range (Recipe.value a f),Set.countable_range _,⟨?_,?_⟩,
    fun i => ⟨.param i,rfl⟩,?_⟩
  · intro b
    obtain ⟨i,rfl⟩ := Profile.onto b
    exact ⟨.finite i,rfl⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨.ap x y,rfl⟩
  rintro i _ ⟨x,rfl⟩
  exact ⟨.choose i x,rfl⟩

variable {M : Set Completion} {z s k : Completion}

theorem omitted_set (h : Splits z s k) (hc : M.Countable) (m : ClosedPrograms M) :
    ∃ P : Completion → Prop, ¬ ∃ q, M q ∧ ∀ x, Data z s x → (app q x = BOT ↔ P x) := by
  obtain ⟨f,hf⟩ := hc.exists_surjective ⟨BOT,m.finite _⟩
  refine ⟨fun x => ∃ i, run z s i = x ∧ app (f i).val x ≠ BOT,?_⟩
  rintro ⟨q,mq,hq⟩
  obtain ⟨i,hi⟩ := hf ⟨q,mq⟩
  have e := hq _ ⟨i,rfl⟩
  have ne : app q (run z s i) ≠ BOT := by
    intro eq
    obtain ⟨j,ej,nj⟩ := e.mp eq
    rw [h.injective ej, hi] at nj
    exact nj eq
  exact ne (e.mpr ⟨i,rfl,by rw [hi]; exact ne⟩)

theorem small_tables (h : Splits z s k) (a : ℕ → Completion) :
    ∃ M : Set Completion, M.Countable ∧ ClosedPrograms M ∧ (∀ i, M (a i)) ∧
      M z ∧ M s ∧ M k ∧ RelativeTables M z s k ∧
      ∃ P : Completion → Prop, ¬ ∃ q, M q ∧ ∀ x, Data z s x → (app q x = BOT ↔ P x) := by
  have c : Complements (Data z s) := complements_iff.mpr (hasKernels_iff.mpr h.selectable.isolated)
  choose g hg using c
  let b : ℕ → Completion
    | 0 => z
    | 1 => s
    | 2 => k
    | n+3 => a n
  obtain ⟨M,hc,m,mb,mg⟩ := countable_closure b (fun _ => g)
  refine ⟨M,hc,m,fun n => mb (n+3),mb 0,mb 1,mb 2,?_,omitted_set h hc m⟩
  exact (relative_tables_iff h m (mb 0) (mb 1) (mb 2)).mpr
    fun p mp => ⟨g p,mg 0 p mp,hg p⟩

end Hstar.Observation.Completion.Reflection
