module

public import Hstar.ConvergenceRE
public import Hstar.Church.NumeralCast
import Hstar.ConjunctionBounds
import Hstar.A.Reduction
import Hstar.StrictPairCompleteness
import Hstar.Pair.JoinObstruction
public import Mathlib.Computability.Reduce
import Hstar.A.GeneratorComplexity

/-! # Totality reduces to membership in a fixed cast that raises a non-error to TOP -/

@[expose] public section

namespace Hstar.PartrecCompiler

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

private theorem join_ne_top {x y : Behavior} (hx : x ≠ TOP) (hy : y ≠ TOP) :
    x ⊔ y ≠ TOP := by
  obtain ⟨m, hm⟩ := (ne_top_iff_killed x).mp hx
  obtain ⟨n, hn⟩ := (ne_top_iff_killed y).mp hy
  refine (ne_top_iff_killed _).mpr ⟨m + n, (killed_sup_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [List.replicate_add, applyList_append, hm, applyList_bot]
  · rw [Nat.add_comm, List.replicate_add, applyList_append, hn, applyList_bot]

/-- Fixed-point membership for a fixed cast T on numbered closed terms. -/
def Member (T : Behavior) (n : ℕ) : Prop :=
  ∃ x : Term, encodeTerm x = n ∧ app T (Algebra.denote x) = Algebra.denote x

private theorem computable_app {f g : Nat.Partrec.Code → Term}
    (hf : Computable fun a => encodeTerm (f a)) (hg : Computable fun a => encodeTerm (g a)) :
    Computable fun a => encodeTerm (.app (f a) (g a)) :=
  Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
    ((Primrec₂.natPair.to_comp).comp hf hg)))

/-- Extract the probe inside the existing constant generator by three applications. -/
private theorem probe_iff (p : Term) :
    let g : Term := .app .k (.app .k (.app .k p))
    TypeConstruction.IsClosure (app aConstructor (Algebra.denote g)) ↔
      (Algebra.denote (.app (.app (.app g .identity) .identity) .identity) : Behavior) = TOP := by
  let k := (Algebra.denote Term.k : Behavior)
  let x := (Algebra.denote p : Behavior)
  let i := (Algebra.denote Term.identity : Behavior)
  change TypeConstruction.IsClosure (app aConstructor (app k (app k (app k x)))) ↔
    app (app (app (app k (app k (app k x))) i) i) i = TOP
  rw [aBind_constant (app k (app k (app k x))) (app k x) (fun r s => by rw [k_apply, k_apply]),
    k_apply, k_apply, k_apply]
  constructor
  · intro h
    have ht := h.extensive TOP
    rw [k_apply] at ht
    exact le_top.antisymm ht
  · intro h
    apply TypeConstruction.isClosure_of_extensive_idempotent
    · intro y
      rw [k_apply, h]
      exact le_top
    · intro y
      rw [k_apply, k_apply]

/-- For any fixed cast raising one non-TOP value to TOP, deciding membership
would decide totality. The reduction does not even need idempotence. -/
theorem totality_manyOne_member (T d : Behavior) (hd : d ≠ TOP) (ht : app T d = TOP) :
    (fun c : Nat.Partrec.Code => ∀ n, (c.eval n).Dom) ≤₀ Member T := by
  obtain ⟨w, rfl⟩ := exists_term d
  obtain ⟨U, hU⟩ := exists_universal_input
  let g := totalityGeneratorTerm U
  let probe (c : Nat.Partrec.Code) : Term :=
    .app (.app (.app (g c) .identity) .identity) .identity
  let test (c : Nat.Partrec.Code) : Term := .app (.app .j w) (probe c)
  have compute : Computable fun c => encodeTerm (test c) := by
    have hi : Computable (fun _ : Nat.Partrec.Code => encodeTerm Term.identity) :=
      Computable.const _
    have hj : Computable (fun _ : Nat.Partrec.Code => encodeTerm (.app .j w)) :=
      Computable.const _
    exact computable_app hj (computable_app (computable_app
      (computable_app (computable_totalityGeneratorTerm U) hi) hi) hi)
  refine ⟨_, compute, fun c => ?_⟩
  have hp : TypeConstruction.IsClosure (app aConstructor (Algebra.denote (g c))) ↔
      (Algebra.denote (probe c) : Behavior) = TOP := probe_iff _
  have hj : (Algebra.denote (test c) : Behavior) =
      Algebra.denote w ⊔ Algebra.denote (probe c) := Algebra.j_apply _ _
  have htop : app T (Algebra.denote (test c)) = TOP := by
    rw [hj]
    exact le_top.antisymm (ht.ge.trans (app_mono le_rfl le_sup_left))
  refine ((totalityGeneratorTerm_spec U hU c).symm.trans hp).trans ?_
  constructor
  · intro h
    exact ⟨_, rfl, by rw [htop, hj, h, sup_top_eq]⟩
  · rintro ⟨x, hx, h⟩
    rw [encodeTerm_injective hx, htop, hj] at h
    exact Classical.byContradiction fun hn => join_ne_top hd hn h.symm

theorem totality_manyOne_div_member :
    (fun c : Nat.Partrec.Code => ∀ n, (c.eval n).Dom) ≤₀ Member div := by
  apply totality_manyOne_member div (Algebra.denote .identity) _ (div_eq_top_of_ne_bot identity_ne_bot)
  exact (ne_top_iff_killed _).mpr ⟨1, Behavior.identity_apply BOT⟩

theorem totality_manyOne_church_member :
    (fun c : Nat.Partrec.Code => ∀ n, (c.eval n).Dom) ≤₀ Member ChurchNumeral.raw := by
  apply totality_manyOne_member _ _ _ ChurchNumeral.raw_diagonal_top
  apply (ne_top_iff_killed _).mpr
  refine ⟨2, ?_⟩
  exact (ChurchNumeral.diagonal_apply ⊥ ⊥).trans (bot_apply _)

/-- A finite convergence certificate for a term applied to a list of arguments.
Checking Found is primitive recursive by PartrecCompiler.primrec_found. -/
def Witness (t : Term) (args : List Term) (e : ℕ) : Prop :=
  Found (encodeTerm (args.foldl Term.app t)) e

private theorem witness_iff (t : Term) (args : List Term) :
    (∃ e, Witness t args e) ↔
      applyList (Algebra.denote t) (args.map Algebra.denote) ≠ ⊥ := by
  induction args generalizing t with
  | nil =>
    change (∃ e, Found (encodeTerm t) e) ↔ (Algebra.denote t : Behavior) ≠ ⊥
    rw [← converges_iff_found, denote_eq, converges_iff_ne_bot]
  | cons x xs ih => exact ih (.app t x)

/-- Exact semantics of deferred comparisons. Each incoming challenge has
a finite witness. Failing to find a response within a budget is inconclusive. -/
theorem compare_iff (t u : Term) :
    (Algebra.denote t : Behavior) ≤ Algebra.denote u ↔
      ∀ args e, Witness t args e → ∃ d, Witness u args d := by
  constructor
  · intro h args e he
    apply (witness_iff u args).mpr
    intro hb
    exact (witness_iff t args).mp ⟨e, he⟩
      (((applyList_mono h _).trans_eq hb).antisymm bot_le)
  · intro h
    apply (traces_le_iff _ _).mp
    intro xs hx
    have reps : ∃ ts : List Term, ts.map Algebra.denote = xs.map ofCode := by
      clear hx
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons x xs ih =>
        obtain ⟨a, ha⟩ := exists_term (ofCode x)
        obtain ⟨ts, hts⟩ := ih
        exact ⟨a :: ts, by rw [List.map_cons, List.map_cons, ha, hts]⟩
    obtain ⟨ts, hts⟩ := reps
    rw [trace_iff_applyList_ne_bot, ← hts, ← witness_iff] at hx ⊢
    exact hx.elim (h ts)

end Hstar.PartrecCompiler
