module

public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Finite stacks characterize completed information order -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)

def run (x : Completion) : List Code → Completion
  | [] => x
  | a :: l => run (x ⋅ embed (Behavior.ofCode a)) l

theorem run_mono {x y : Completion} (h : x ≤ y) (l : List Code) : run x l ≤ run y l := by
  induction l generalizing x y with
  | nil => exact h
  | cons _ _ ih => exact ih (app_mono h le_rfl)

theorem run_finite (t : Code) (l : List Code) :
    run (embed (Behavior.ofCode t)) l = embed (Behavior.ofCode (t.applyArgs l)) := by
  induction l generalizing t with
  | nil => rfl
  | cons _ _ ih => rw [run,app_embed,Behavior.app_ofCode,ih]; rfl

theorem run_bot (l : List Code) : run BOT l = BOT := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [run,bot_apply,ih]

theorem live (x : Completion) : [] ∈ x.carrier ↔ x ≠ BOT := by
  constructor
  · intro h e
    subst x
    change [] ∈ Behavior.traces ⊥ at h
    rw [Behavior.traces_bot] at h
    exact h
  intro h
  by_contra k
  apply h
  refine le_antisymm ?_ (embed_bot_le _)
  intro l hl
  obtain ⟨b, hb, hx⟩ := x.covered hl
  obtain ⟨t,rfl⟩ := Behavior.ofCode_surjective b
  exact (k (hx ((Observation.probe_nil t).mpr (Observation.Probe.converges hb)))).elim

theorem trace (x : Completion) (l : List Code) : l ∈ x.carrier ↔ run x l ≠ BOT := by
  induction l generalizing x with
  | nil => exact live x
  | cons a l ih =>
    rw [run,← ih,app_left,mem_iSup]
    constructor
    · intro k
      obtain ⟨b,j,h⟩ := x.covered k
      exact ⟨⟨b,h⟩,(Behavior.mem_traces_app _ _ _).mpr j⟩
    rintro ⟨b,h⟩
    exact b.property ((Behavior.mem_traces_app _ _ _).mp h)

theorem stack_order {x y : Completion} :
    x ≤ y ↔ ∀ l, run x l ≠ BOT → run y l ≠ BOT :=
  ⟨fun h l a => (trace y l).mp (h ((trace x l).mpr a)),
   fun h l a => (trace y l).mpr (h l ((trace x l).mp a))⟩

theorem expose {x : Completion} (a : x ≠ BOT) :
    ∃ n, run x (List.replicate n Code.top) = TOP := by
  obtain ⟨b,h,i⟩ := x.covered ((live x).mpr a)
  obtain ⟨t,rfl⟩ := Behavior.ofCode_surjective b
  obtain ⟨n,k⟩ := (Observation.probe_nil t).mp h
  have e := equiv_top_of_all_stacks (t := t.applyArgs (List.replicate n .top))
    (fun args => (succeeds_applyArgs t _ args).mpr (k.append args))
  refine ⟨n,le_antisymm (le_embed_top _) ?_⟩
  apply le_trans _ (run_mono (x := embed (Behavior.ofCode t)) i _)
  rw [run_finite]
  exact (embed_le_iff ..).mpr e.2

theorem extreme {x : Completion} (a : x ⋅ TOP ≤ x) : x = BOT ∨ x = TOP := by
  by_cases k : x = BOT
  · exact .inl k
  obtain ⟨n,t⟩ := expose k
  right
  refine le_antisymm (le_embed_top _) ?_
  rw [← t]
  clear t
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [List.replicate_succ,run]
    exact (run_mono a _).trans ih

end Dependent
end Hstar.Observation.Completion
