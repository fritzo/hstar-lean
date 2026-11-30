module

public import Hstar.GenericABind.FiniteChoice
public import Hstar.CostDemand
import Hstar.Clocked.Projection
import Hstar.Head.SpineInversion
import Hstar.Pair.Enumeration
import Hstar.Head.Readback

/-! Exposing a finite pair choice consumes concrete head steps and
retains the callback's successful computation with both fields. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

private theorem pair_callback_cost (r sec callback : Code) (args : List Code) {fuel : Nat}
    (h : Within fuel (.ofTerm .pair) (r :: sec :: callback :: args)) :
    ∃ cost, cost < fuel ∧ Within cost callback (r :: sec :: args) := by
  let m := (r :: sec :: args).length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) (r :: sec :: args) rfl
  have hlen : (etaPending m).length = m := by
    simp only [etaPending, List.length_reverse, List.length_ofFn]
  have hsplit : ∃ (i j : Fin (m + 1)) (rest : List (Fin (m + 1))), etaPending m = i :: j :: rest := by
    cases hstack : etaPending m with
    | nil => rw [hstack] at hlen; simp [m] at hlen
    | cons i stack =>
      cases stack with
      | nil => rw [hstack] at hlen; simp [m] at hlen
      | cons j rest => exact ⟨i, j, rest, rfl⟩
  obtain ⟨i, j, rest, hsplit⟩ := hsplit
  let t : HeadExpr (Fin (m + 1)) := .const (.ofTerm .pair)
  let stack := [.var i, .var j, .var (Fin.last m)] ++ rest.map HeadExpr.var
  have hbound (env : Fin (m + 1) → Behavior) :
      t.evalStack env stack ≤ applyList (env (Fin.last m)) ((etaPending m).map env) := by
    simp only [t, stack, HeadExpr.evalStack, HeadExpr.eval, List.cons_append, List.nil_append,
      List.map_cons, List.map_map, Function.comp_def, applyList, hsplit]
    rw [← Behavior.denote_eq]
    change applyList (app (Algebra.pair (env i) (env j)) (env (Fin.last m))) _ ≤ _
    rw [Behavior.pair_apply]
  have hcodes := (Behavior.etaPending_values m inputs callback).trans hinputs
  simp only [hsplit, List.map_cons, List.cons.injEq] at hcodes
  obtain ⟨hi, hj, hrest⟩ := hcodes
  have hs : stack.map (HeadExpr.instantiate (Fin.snoc inputs callback)) = r :: sec :: callback :: args := by
    simp only [stack, List.cons_append, List.nil_append, List.map_cons, HeadExpr.instantiate,
      Fin.snoc_last, hi, hj, List.map_map, Function.comp_def]
    exact congrArg (fun tail => r :: sec :: callback :: tail) hrest
  obtain ⟨cost, _, hrun, hlt⟩ := canonical_spine_cost fuel m t stack hbound inputs callback
    (r :: sec :: args) (by rw [hinputs]; exact CostDemand.list_refl _ _) (by rwa [hs])
  refine ⟨cost, hlt ?_, hrun⟩
  intro v hv
  change (HeadExpr.const (.ofTerm .pair) : HeadExpr (Fin (m + 1))) = .var v at hv
  cases hv

theorem pair_choice_head_cost (ps : List PairChoice) {fuel : Nat} {f : Code} {args : List Code}
    (h : Within fuel (.ofTerm (PairChoice.joinTerm ps)) (f :: args)) :
    ∃ p ∈ ps, ∃ cost, cost < fuel ∧
      Within cost f (.ofTerm p.retractionTerm :: .ofTerm p.sectionTerm :: args) := by
  induction ps generalizing fuel with
  | nil =>
    have hnonzero : ofCode (.ofTerm .bottom) ≠ ⊥ :=
      (converges_iff_ne_bot _).mp ⟨_, h.succeeds.top_stack⟩
    rw [← Behavior.denote_eq, denote_bottom] at hnonzero
    exact (hnonzero rfl).elim
  | cons p ps ih =>
    change Within fuel (.app (.app .j (.ofTerm p.term)) (.ofTerm (PairChoice.joinTerm ps))) (f :: args) at h
    cases h with
    | app h =>
      cases h with
      | app h =>
        cases h with
        | j_right h =>
          obtain ⟨q, hq, cost, hlt, hr⟩ := ih h
          exact ⟨q, List.mem_cons_of_mem _ hq, cost, by omega, hr⟩
        | j_left h =>
          change Within _ (.app (.app (.ofTerm .pair) (.ofTerm p.retractionTerm))
            (.ofTerm p.sectionTerm)) (f :: args) at h
          cases h with
          | app h =>
            cases h with
            | app h =>
              obtain ⟨cost, hlt, hr⟩ := pair_callback_cost _ _ f args h
              exact ⟨p, List.mem_cons_self, cost, by omega, hr⟩

def PairChoice.applyJoin (ps : List PairChoice) (f : Code) : Code :=
  ps.foldr (fun p rest => Code.join (.app (.app f (.ofTerm p.retractionTerm)) (.ofTerm p.sectionTerm)) rest) .bot

private theorem choice_application_within (ps : List PairChoice) (f : Code) (args : List Code)
    {fuel : Nat} (h : Within fuel (.app (.ofTerm (PairChoice.joinTerm ps)) f) args) :
    ∃ k, k ≤ fuel ∧ Within k (PairChoice.applyJoin ps f) args := by
  induction ps generalizing fuel with
  | nil =>
    cases h with
    | app h =>
      obtain ⟨p, hp, _, _, _⟩ := pair_choice_head_cost [] h
      cases hp
  | cons p ps ih =>
    change Within fuel
      (.app (.app (.app .j (.ofTerm p.term)) (.ofTerm (PairChoice.joinTerm ps))) f) args at h
    cases h with
    | app h =>
      cases h with
      | app h =>
        cases h with
        | app h =>
          cases h with
          | j_right h =>
            obtain ⟨k, hk, hr⟩ := ih (.app h)
            exact ⟨k + 3, by omega, .app (.app (.j_right hr))⟩
          | j_left h =>
            have hc : Within _ (.app (.app (.ofTerm .pair) (.ofTerm p.retractionTerm))
                (.ofTerm p.sectionTerm)) (f :: args) := h
            cases hc with
            | app hc =>
              cases hc with
              | app hc =>
                obtain ⟨k, hk, hr⟩ := pair_callback_cost _ _ f args hc
                exact ⟨k + 5, by omega, .app (.app (.j_left (.app (.app hr))))⟩

theorem pair_choice_application_demand (ps : List PairChoice) (f : Code) (fuel : Nat) :
    CostDemand fuel (.app (.ofTerm (PairChoice.joinTerm ps)) f) (PairChoice.applyJoin ps f) :=
  CostDemand.of_head_transfer _ _ _ (fun _ _ args h => choice_application_within ps f args h)

end Hstar.GenericABind
