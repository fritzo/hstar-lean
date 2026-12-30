module

public import Hstar.Oracle.WorkMenu

/-! # Replay specific instances of selected clauses with an explicit list of intermediate facts
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Replay

/-- The index is zero based. Rows using fewer than two variables ignore the remaining values. -/
inductive Step where
  | row (b : Block) (i : Fin b.rules.length) (x y : Term)
  | apply (f x y : Term)
  | chain (x y z : Term)

def assign (x y : Term) (i : ℕ) := if i = 0 then x else y

def Step.rule : Step → Rule
  | .row b i x y => b.rules.get i (assign x y)
  | .apply f x y => ⟨[.eq x y],.eq (.app f x) (.app f y)⟩
  | .chain x y z => ⟨[.eq x y,.eq y z],.eq x z⟩

def Step.needs : Step → Block
  | .row b i _ _ =>
    ⟨[b.rules.get i],b.sound.sub (by
      intro q h
      rw [List.mem_singleton] at h
      exact h.symm ▸ List.get_mem ..)⟩
  | _ => ⟨[],nil⟩

theorem Step.fire (a : Step) {s : Bundle} (h : a.needs.rules ⊆ s) : Fires s a.rule := by
  cases a with
  | row b i x y =>
    intro d
    exact .fire (h (.head _)) (assign x y) (List.forall_iff_forall_mem.mp d)
  | apply f x y => exact fun d => .ap (.refl f) d
  | chain x y z => exact fun d => .trans d.1 d.2

def Ready : List Claim → List Step → Claim → Prop
  | known, [], goal => goal ∈ known
  | known, a :: more, goal =>
    a.rule.inputs.Forall (· ∈ known) ∧ Ready (a.rule.output :: known) more goal

def useRows (trace : List Step) := Block.assemble (trace.map Step.needs)

theorem derive {known : List Claim} {trace : List Step} {goal : Claim} {s : Bundle}
    (d : Ready known trace goal) (h : (useRows trace).rules ⊆ s)
    (k : ∀ p ∈ known, Proves s p) : Proves s goal := by
  induction trace generalizing known with
  | nil => exact k goal d
  | cons a t ih =>
    have r : a.needs.rules ⊆ s := fun _ m => h (List.mem_append_left _ m)
    apply ih d.2 (fun _ m => h (List.mem_append_right _ m))
    intro p j
    rcases List.mem_cons.mp j with rfl | i
    · exact a.fire r (List.forall_iff_forall_mem.mpr fun q u =>
        k q (List.forall_iff_forall_mem.mp d.1 _ u))
    exact k _ i

/-- A reproducible test includes a semantic check of its starting facts. -/
structure Test where
  known : List Claim
  trace : List Step
  goal : Claim
  seeds : known.Forall Claim.True
  ready : Ready known trace goal

def Test.system (t : Test) := (useRows t.trace).combine ⟨t.known.map assume,assumed t.seeds⟩

theorem Test.replay (t : Test) : Proves t.system.rules t.goal := by
  apply derive t.ready (fun _ m => List.mem_append_left _ m)
  intro p i
  have h : assume p ∈ t.system.rules := List.mem_append_right _ (List.mem_map_of_mem i)
  exact .fire h (fun _ => .bottom) (fun _ m => by cases m)

theorem Test.sound (t : Test) : t.goal.True := t.replay.sound t.system.sound

end Replay

end Hstar.Observation.Completion.Reflection.Work
