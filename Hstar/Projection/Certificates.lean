module

public import Hstar.Projection.Logic
public import Hstar.Oracle.WorkRuleTruth
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Two presentations of trace induction

The second version replaces the two conditional rules with closed
sequents about independent variables. Logical specialization may still
construct tuples, so this transformation alone gives no speed guarantee.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Unified
open Reflection Work Signed TraceTest
open Signed.Native (Law reading)
open Seeded.Clauses (dot)
open DataTerms (value)
open Formal (first second)
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ⋆ " => Expr.app
local infixr:60 " ◇ " => dot
local infixl:70 " ▹ " => Term.app
local infixl:70 " •ₐ " => app

def state : Law :=
  let a := c .c ⋆ c .b ⋆ v 2
  ⟨[.eq ((c .b ⋆ v 2) ◇ v 0) (a ◇ v 1)],
    .eq ((c machine ⋆ v 0) ◇ a) (a ◇ (c machine ⋆ v 1))⟩

def swap : Law :=
  let o := Schema.watch (v 0) (v 1)
  ⟨[.eq (o ⋆ v 2) (o ⋆ v 3)],.eq (o ◇ (c .c ⋆ v 2)) (o ◇ (c .c ⋆ v 3))⟩

theorem state_valid : state.valid := fun σ => natural (d := σ 0) (e := σ 1) (r := σ 2)

theorem swap_valid : swap.valid := by
  intro σ
  have i : value .c •ₐ (value machine •ₐ σ 0) •ₐ σ 1 = test (σ 0) (σ 1) :=
    (test_machine ..).symm
  simp only [swap,Schema.watch,List.Forall,Signed.Native.Atom.meaning,Signed.Native.Atom.parts,
    Signed.Native.Atom.signed,dot,Signed.Native.interpret,i]
  exact transpose_law _ _ _ _

def certificates : Bundle := [assume state.certificate,assume swap.certificate,changeOutput]

def closedTraces (p : FirstOrder.Form 0) := FirstOrder.Key.compact true p ++ (bridges ++ certificates) ++
  exchange.map Schema.Clause.family

def alternative := closedTraces premise

theorem closedTraces_ok {p : FirstOrder.Form 0} (k : Certified (FirstOrder.Key.compact true p)) :
    Certified (closedTraces p) := by
  have l : Certified (exchange.map Schema.Clause.family) :=
    certified.sub fun _ m => List.mem_append_right _ m
  apply Certified.append _ l
  apply Certified.append k
  apply Certified.append bridges_sound
  apply certified_cons (fun _ _ => state.exact_meaning.mpr state_valid)
  apply certified_cons (fun _ _ => swap.exact_meaning.mpr swap_valid)
  exact rows_sound.sub fun _ m => .tail _ (.tail _ m)

theorem alternative_ok : Certified alternative :=
  closedTraces_ok (certified.sub fun _ m => List.mem_append_left _ (List.mem_append_left _ m))

theorem trace_core (p : FirstOrder.Form 0) : core true ⊆ closedTraces p :=
  fun _ m => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m))

theorem alt_core : core true ⊆ alternative := trace_core premise

theorem linked_eq_of {s : Bundle} (d : core true ⊆ s) (x y : Term) : reading.Linked s (.eq x y) := by
  intro t i a m
  rcases m with rfl | m
  · have h := List.Subset.trans d i
    have k (z : Term) : Proves t (.eq (.k ▹ z ▹ .k) z) := by
      apply equations h
      apply Delta.red.beta
      rw [Audit.act,Audit.act,Algebra.k_apply]
    apply Iff.trans _ (equality_exchange h (.k ▹ x) (.k ▹ y)).symm
    exact ⟨fun p => .ap (.refl _) p,fun p => .trans (.symm (k x)) (.trans (.ap p (.refl _)) (k y))⟩
  cases m

theorem linked_eq (x y : Term) : reading.Linked alternative (.eq x y) :=
  linked_eq_of alt_core x y

theorem trace_evidence (u : FirstOrder.Form 0) (r : Family) (m : r ∈ rows) (σ : ℕ → Term) :
    reading.Evidence (closedTraces u) (r σ) := by
  have k : certificates ⊆ (closedTraces u) :=
    fun _ j => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ j))
  rcases List.mem_cons.mp m with rfl | m
  · refine ⟨?_,linked_eq_of (trace_core u) _ _,fun p j => ?_⟩
    · have h : Proves (closedTraces u) state.certificate :=
        .fire (k (.head _)) (fun _ => .k) (fun _ i => nomatch i)
      exact state.instantiate (trace_core u) h
        (fun | 0 => first ▹ σ 0 | 1 => second ▹ σ 0 | _ => σ 1)
    obtain rfl := List.mem_singleton.mp j
    exact linked_eq_of (trace_core u) _ _
  rcases List.mem_cons.mp m with rfl | m
  · refine ⟨?_,linked_eq_of (trace_core u) _ _,fun p j => ?_⟩
    · have h : Proves (closedTraces u) swap.certificate :=
        .fire (k (.tail _ (.head _))) (fun _ => .k) (fun _ i => nomatch i)
      exact swap.instantiate (trace_core u) h
        (fun | 0 => first ▹ σ 0 | 1 => second ▹ σ 0 | 2 => first ▹ σ 1 | _ => second ▹ σ 1)
    obtain rfl := List.mem_singleton.mp j
    exact linked_eq_of (trace_core u) _ _
  obtain rfl := List.mem_singleton.mp m
  refine ⟨?_,linked_eq_of (trace_core u) _ _,fun _ j => nomatch j⟩
  exact (linked_eq_of (trace_core u) _ _ _ (List.Subset.refl _) _ (.inl rfl)).mp
    (.fire (k (.tail _ (.tail _ (.head _)))) σ (fun _ i => nomatch i))

theorem migrateTraces (u : FirstOrder.Form 0) {p : Claim}
    (d : Proves (FirstOrder.Key.compact true u ++ (bridges ++ rows) ++
      exchange.map Schema.Clause.family) p) : Proves (closedTraces u) p := by
  have k : Handles (Proves (closedTraces u)) rows :=
    fun r m σ _ _ dir => Reading.apply_rule (trace_core u) (List.Subset.refl _) (trace_evidence u r m σ) dir
  refine replay (((native ?_).append ((native ?_).append k)).append (native ?_)) d
  · exact fun _ m => List.mem_append_left _ (List.mem_append_left _ m)
  · exact fun _ m => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ m))
  exact fun _ m => List.mem_append_right _ m


theorem evidence (r : Family) (m : r ∈ rows) (σ : ℕ → Term) :
    reading.Evidence alternative (r σ) := trace_evidence premise r m σ

theorem migrate {p : Claim} (d : Proves bundle p) : Proves alternative p :=
  migrateTraces premise d

/-! ## Arity of the trace machine

The proposed name denotes the existing finite term. All partial
applications up to three arguments stay strictly between the bounds.
The fourth argument selects from a pair.
-/

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "M" => value machine

def Separated (p : Completion) := (¬ TOP ≤ p) ∧ ¬ p ≤ BOT

private theorem apart : ¬ TOP ≤ BOT := by
  intro h
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le ((embed_le_iff _ _).mp h))

theorem Separated.before {p x : Completion} (i : Separated (p •ₐ x)) : Separated p := by
  constructor
  · intro k
    have j := app_mono k (le_rfl : x ≤ x)
    rw [top_apply] at j
    exact i.1 j
  intro k
  have j := app_mono k (le_rfl : x ≤ x)
  rw [bot_apply] at j
  exact i.2 j

theorem fourth (d f x : Completion) :
    M •ₐ d •ₐ f •ₐ x •ₐ BOT = BOT ∧ M •ₐ d •ₐ f •ₐ x •ₐ TOP = TOP := by
  rw [machine_at,TraceTest.unfold,Horn.pair_at,Horn.pair_at,bot_apply,bot_apply,top_apply,top_apply]
  exact ⟨rfl,rfl⟩

theorem three (d f x : Completion) : Separated (M •ₐ d •ₐ f •ₐ x) := by
  constructor
  · intro k
    have j := app_mono k (le_rfl : BOT ≤ BOT)
    rw [top_apply,(fourth ..).1] at j
    exact apart j
  intro k
  have j := app_mono k (le_rfl : TOP ≤ TOP)
  rw [bot_apply,(fourth ..).2] at j
  exact apart j

theorem two_args (d f : Completion) : Separated (M •ₐ d •ₐ f) := (three d f BOT).before
theorem one_arg (d : Completion) : Separated (M •ₐ d) := (two_args d BOT).before
theorem machine_bounds : Separated M := (one_arg BOT).before

/-- The first transition can be read back by following one edge of the trace. -/
theorem recover (d a x : Completion) :
    value first •ₐ (value second •ₐ (M •ₐ d •ₐ value .identity •ₐ x) •ₐ a) =
      d •ₐ a •ₐ x := by
  rw [machine_at,TraceTest.unfold,second_value,Shallow.Basis.tl_pair,TraceTest.next,
    TraceTest.unfold,first_value,Shallow.Basis.hd_pair]
  exact identity_apply _

theorem machine_order (d e : Completion) : M •ₐ d ≤ M •ₐ e ↔ d ≤ e := by
  refine ⟨fun h => ?_,app_mono le_rfl⟩
  apply le_of_app_le
  intro a
  apply le_of_app_le
  intro x
  rw [← recover d,← recover e]
  exact app_mono le_rfl (app_mono (app_mono le_rfl
    (app_mono (app_mono h le_rfl) le_rfl)) le_rfl)

end Hstar.Observation.Completion.Projection.Unified
