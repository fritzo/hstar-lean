module

public import Hstar.Oracle.CantorStep

/-! # A least unary predicate gives an exact calculus for binary stream tests -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)

namespace Cantor

/-- Two rules. The premise of the first is native negative order. -/
inductive Derives : Completion → Prop where
  | stop (f) : ¬ f •ₐ BOT ≤ BOT → Derives f
  | split (f) : Derives (rest f false) → Derives (rest f true) → Derives f

theorem first (f : Completion) : (¬ f •ₐ BOT ≤ BOT) ↔ enough f 0 := by
  rw [zero]
  exact ⟨fun h j => h j.le,fun h j => h (le_antisymm j (embed_bot_le _))⟩

theorem exact (f : Completion) : Derives f ↔ live f := by
  constructor
  · intro h
    induction h with
    | stop g i => exact (finite_depth g).mpr ⟨0,(first g).mp i⟩
    | split g _ _ a b => exact (halves g).mpr ⟨a,b⟩
  intro h
  obtain ⟨n,i⟩ := (finite_depth f).mp h
  clear h
  change enough f n at i
  induction n generalizing f with
  | zero => exact .stop _ ((first _).mpr i)
  | succ n ih =>
    rw [next] at i
    exact .split _ (ih _ (i false)) (ih _ (i true))

/-- A list, newest step first, may refer to the same premise twice. -/
inductive Checked : List Completion → Prop where
  | nil : Checked []
  | stop {l} (f) : Checked l → ¬ f •ₐ BOT ≤ BOT → Checked (f :: l)
  | split {l} (f) : Checked l → rest f false ∈ l → rest f true ∈ l → Checked (f :: l)

theorem height {l : List Completion} (h : Checked l) :
    ∀ f ∈ l, enough f l.length := by
  induction h with
  | nil => simp
  | stop f _ i ih =>
    rw [List.forall_mem_cons]
    exact ⟨later ((first f).mp i) (Nat.zero_le _),
      fun g j => later (ih g j) (Nat.le_succ _)⟩
  | split f _ a b ih =>
    rw [List.forall_mem_cons,List.length_cons]
    refine ⟨(next _ _).mpr ?_,fun g j => later (ih g j) (Nat.le_succ _)⟩
    intro t
    cases t
    · exact ih _ a
    exact ih _ b

theorem sound {l : List Completion} (h : Checked l) {f} (i : f ∈ l) : live f :=
  (finite_depth f).mpr ⟨_,height h f i⟩

end Cantor

end Hstar.Observation.Completion.Discovery
