module

public import Hstar.Oracle.MealyRetract
public import Hstar.Oracle.VectorObservationLimit
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.ChoicesCorners
import Hstar.Oracle.VectorApproximation

/-! # No universal comparison even when the vector arguments are required to preserve prefixes -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "TOP" => embed (Top.top : Behavior)

open StreamOrder (bit bit_separated)
open Relabel.Cover

def domain := {t | ∃ F, Runs bit bit t F ∧ Causal (flatten F)}

theorem domain_iff (t : Completion) : t ∈ domain ↔ t ∈ operators ∧
    value inspect •ₐ (value onlineProgram •ₐ t) = value inspect •ₐ t := by
  rw [typed]
  constructor
  · rintro ⟨F,h,i⟩
    exact ⟨⟨F,h⟩,(causal_iff h).mpr i⟩
  rintro ⟨⟨F,h⟩,i⟩
  exact ⟨F,h,(causal_iff h).mp i⟩

def sample : ℕ → Term
  | 0 => output true
  | n+1 => sample n ◆ derivative true

def sequence (f : Word → Word) : ℕ → Bool
  | 0 => online.out f true
  | n+1 => sequence (residual f [true]) n

theorem sample_at {f : Word → Word} {q : Completion} (h : Preserves f)
    (i : Implements f q) (n : ℕ) : value (sample n) •ₐ q = bit (sequence f n) := by
  induction n generalizing f q with
  | zero => exact observe h i _
  | succ n ih =>
    rw [sample,value_comp,comp_apply,sequence]
    exact ih (h.tail _) (advance h i _)

def clock (a : ℕ → Bool) : Machine ℕ where
  step i _ := i+1
  out i _ := a i

theorem sequence_clock (a : ℕ → Bool) (n i : ℕ) : sequence ((clock a).run i) n = a (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [sequence, Machine.remaining, ih]
    change a (i+1+n) = _
    congr 1
    omega

theorem obstruction : ¬ Checks domain (· = TOP) := by
  have e (t) : ∃ s : ℕ → Bool, t ∈ domain → ∀ n, value (sample n) •ₐ (value forget •ₐ t) = bit (s n) := by
    by_cases h : t ∈ domain
    · obtain ⟨F,i,_⟩ := h
      exact ⟨_, fun _ => sample_at (flatten_length F) (forget_at i)⟩
    exact ⟨fun _ => false,fun i => (h i).elim⟩
  choose s k using e
  have r : Bits domain s (fun n => value (sample n) ○ value forget) := by
    intro t i n
    rw [comp_apply]
    exact k t i n
  refine no_bits r ?_ rfl Choices.extremes
  intro a
  let F := asArrow _ ((clock a).causal 0)
  have i : realize F ∈ domain :=
    ⟨F,realizes F,by rw [show flatten F = _ from flatten_arrow ((clock a).causal 0)]
                     exact (clock a).causal _⟩
  refine ⟨_,i,?_⟩
  funext n
  apply bit_separated.injective
  rw [← k _ i, sample_at (flatten_length F) (forget_at (realizes F))]
  unfold F
  rw [flatten_arrow,sequence_clock,Nat.zero_add]

theorem no_observer (r : Completion) : ¬ TraceTest.Observes domain r := by
  intro h
  apply obstruction
  refine ⟨value K •ₐ (r •ₐ (value K •ₐ TOP)),r,fun f => ?_⟩
  rw [vk,h _ _]
  exact forall_congr' fun x => forall_congr' fun _ => by
    rw [vk]
    exact ⟨fun k => k.ge,fun k => le_antisymm (le_embed_top _) k⟩

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
