module

public import Hstar.Projection.Logic
public import Hstar.Oracle.WorkRuleTruth
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Two presentations of trace induction

The second version replaces the general transition rule with a closed
sequent about independent variables. Logical specialization may still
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

theorem state_valid : state.valid := fun σ => natural (d := σ 0) (e := σ 1) (r := σ 2)

def certificates : Bundle := [assume state.certificate,sameState,changeOutput]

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
  exact rows_sound.sub fun _ m => .tail _ m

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

theorem state_evidence (u : FirstOrder.Form 0) (σ : ℕ → Term) :
    reading.Evidence (closedTraces u) (changeState σ) := by
  refine ⟨?_,linked_eq_of (trace_core u) _ _,fun p j => ?_⟩
  · have h : Proves (closedTraces u) state.certificate :=
      .fire (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (.head _)))) (fun _ => .k) (fun _ i => nomatch i)
    exact state.instantiate (trace_core u) h
      (fun | 0 => first ▹ σ 0 | 1 => second ▹ σ 0 | _ => σ 1)
  obtain rfl := List.mem_singleton.mp j
  exact linked_eq_of (trace_core u) _ _

theorem migrateTraces (u : FirstOrder.Form 0) {p : Claim}
    (d : Proves (FirstOrder.Key.compact true u ++ (bridges ++ rows) ++
      exchange.map Schema.Clause.family) p) : Proves (closedTraces u) p := by
  have k : Handles (Proves (closedTraces u)) rows := by
    intro r m
    rcases List.mem_cons.mp m with rfl | m
    · exact fun σ _ _ dir => Reading.apply_rule (trace_core u) (List.Subset.refl _) (state_evidence u σ) dir
    have i : [sameState,changeOutput] ⊆ closedTraces u :=
      fun _ j => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ j)))
    exact native i r m
  refine replay (((native ?_).append ((native ?_).append k)).append (native ?_)) d
  · exact fun _ m => List.mem_append_left _ (List.mem_append_left _ m)
  · exact fun _ m => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ m))
  exact fun _ m => List.mem_append_right _ m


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

/-- A candidate alternative name for the observer with the seed argument second. -/
def observer := Term.c.comp machine

theorem observer_at (d z f : Completion) :
    value observer •ₐ d •ₐ z •ₐ f = M •ₐ d •ₐ f •ₐ z := by
  rw [observer,DataTerms.value_comp,comp_apply,
    show value Term.c = embed (Algebra.denote Term.c) by rfl,tran_apply]

theorem observer_bounds (d z f : Completion) :
    Separated (value observer) ∧ Separated (value observer •ₐ d) ∧
      Separated (value observer •ₐ d •ₐ z) ∧ Separated (value observer •ₐ d •ₐ z •ₐ f) := by
  have t : Separated (value observer •ₐ d •ₐ z •ₐ f) := by
    rw [observer_at]
    exact three ..
  exact ⟨t.before.before.before,t.before.before,t.before,t⟩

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

/-! ## Testing fixed-point induction for different transitions

The least-fixed-point inequality needs only an unfolding. For the
reverse direction a uniqueness-based proof needs uniqueness of the
specific trace step. No uniqueness assumption enters the certified rows.
-/
namespace StateChange
variable {d e r : Completion}

theorem fixed (h : intertwines d e r) (f : Completion) :
    app (node d (comp f r)) (comp (record e f) r) = comp (record e f) r := by
  apply ext_app
  intro x
  rw [node_at,comp_apply,comp_apply,TraceTest.unfold]
  apply congrArg (pair _)
  apply ext_app
  intro a
  rw [comp_apply,comp_apply,tran_apply,inter_iff.mp h,TraceTest.next]

theorem lower (h : intertwines d e r) (f : Completion) :
    record d (comp f r) ≤ comp (record e f) r :=
  Y_le (fixed h f).le

theorem via_unique (h : intertwines d e r)
    (u : ∀ f, UniqueFix (node d (comp f r))) :
    comp (app M d) (app (app (value .c) (value .b)) r) =
      comp (app (app (value .c) (value .b)) r) (app M e) := by
  apply ext_app
  intro f
  rw [comp_apply,comp_apply,show value .c = embed (Algebra.denote Term.c) by rfl,
    tran_apply,tran_apply,machine_at,machine_at]
  exact ((u f).solve (fixed h f)).symm

/-- Even a fixed transition and output cannot erase an arbitrary
continuation in finitely many unfoldings. Each tail exposes one more step. -/
def expand (d f : Completion) : ℕ → Completion → Completion
  | 0, t => t
  | n + 1, t => app (node d f) (expand d f n t)

theorem tails (d f : Completion) (n : ℕ) (z : Completion) :
    app (expand d f n BOT) z ≠ app (expand d f n TOP) z := by
  induction n generalizing z with
  | zero =>
    rw [expand,expand,bot_apply,top_apply]
    exact fun i => Behavior.bot_ne_top (embedding.injective i)
  | succ n ih =>
    intro k
    have i := congrArg (fun t => app (app (value second) t) BOT) k
    simp only [expand,node_at,second_value,Shallow.Basis.tl_pair,comp_apply] at i
    exact ih _ i

end StateChange

end Hstar.Observation.Completion.Projection.Unified
