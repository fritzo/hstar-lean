module

public import Hstar.ContextCancellation
public import Hstar.Clocked.SectionJoin
import Hstar.AdjointPairs
import Hstar.BoundedHeadExact
import Hstar.Pair.HeadJoin
import Hstar.PermutationReconstruction
import Hstar.StrictPairCompleteness

/-!
# Reconstruction by successful source computation length

Symbolic head capture discharges ordinary computation, and exact
cancellation handles uniform retraction contexts and R (S x ⊔ S y) with any pending arguments. The remaining
premise is the correlated retraction step when the first argument vanishes
at DIV/BOT and is neither of these forms.
-/

@[expose] public section

namespace Hstar.Observation

def ResidualRetractionStep : Prop := ∀ fuel : Nat,
  (∀ k, k < fuel → ExactStateReconstruction k) →
  ∀ (a : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2))) (r sec : Code),
    Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec) →
    a.eval (Behavior.pairEnv Behavior.div ⊥) = ⊥ →
    (∀ ctx : HeadExpr (Fin 3), RetractionContext ctx → ∀ x, a ≠ ctx.fillPayload x) →
    (∀ x y, a ≠ HeadExpr.join (.app (.var 0) x) (.app (.var 0) y)) →
    Within fuel r (a.instantiate (pairCodeEnv r sec) :: args.map (HeadExpr.instantiate (pairCodeEnv r sec))) →
      ∃ p : Behavior.PairData, Behavior.GeneratedPair p ∧
        Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
          (HeadExpr.var 1).evalStack (Behavior.pairEnv p.1 p.2) (a :: args) ≠ ⊥

theorem states_of_retraction_step (hstep : ResidualRetractionStep) : ∀ fuel, ExactStateReconstruction fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t args r sec hadm hsource
    classical
    by_cases ht : ∃ v, t = .var v
    · obtain ⟨v, rfl⟩ := ht
      cases v using Fin.cases with
      | zero =>
        apply Behavior.safety_generated.exact_state (.var 0) args
        change Behavior.applyList ⊤ _ ≠ ⊥
        rw [Behavior.applyList_top]
        exact _root_.top_ne_bot
      | succ v =>
        have hv : v = 0 := Subsingleton.elim _ _
        subst v
        cases args with
        | nil =>
          refine ⟨(Algebra.denote .identity, Algebra.denote .identity),
            Behavior.identity_pair_generated, Algebra.identity_comp _, ?_⟩
          change (Algebra.denote .identity : Behavior) ≠ ⊥
          intro hz
          have hh := congrArg (fun f : Behavior => Behavior.app f ⊤) hz
          rw [Behavior.identity_apply, Behavior.bot_apply] at hh
          exact Behavior.bot_ne_top hh.symm
        | cons a args =>
          by_cases ha : a.eval (Behavior.pairEnv Behavior.div ⊥) = ⊥
          · by_cases hs : ∃ (ctx : HeadExpr (Fin 3)), RetractionContext ctx ∧
                ∃ x, a = ctx.fillPayload x
            · obtain ⟨ctx, hctx, x, rfl⟩ := hs
              exact reconstruct_retraction_context fuel ih ctx hctx x args r sec hadm hsource
            · by_cases hj : ∃ x y, a = HeadExpr.join (.app (.var 0) x) (.app (.var 0) y)
              · obtain ⟨x, y, rfl⟩ := hj
                exact reconstruct_join_sections fuel ih x y args r sec hadm hsource
              · apply hstep fuel ih a args r sec hadm ha ?_ ?_ hsource
                · intro ctx hctx x hx
                  exact hs ⟨ctx, hctx, x, hx⟩
                · intro x y hxy
                  exact hj ⟨x, y, hxy⟩
          · apply Behavior.strictness_generated.exact_state (.var 1) (a :: args)
            change Behavior.applyList (Behavior.app Behavior.div
              (a.eval (Behavior.pairEnv Behavior.div ⊥))) _ ≠ ⊥
            rw [Behavior.div_eq_top_of_ne_bot ha, Behavior.applyList_top]
            exact _root_.top_ne_bot
    · obtain ⟨result, cost, hr, hc, hcost, halt⟩ :=
        headExplore.captures_full (pairCodeEnv r sec) fuel t args hsource
      have he := headExplore.sound fuel t args result hr
      cases result with
      | top =>
        refine ⟨(Algebra.denote .identity, Algebra.denote .identity),
          Behavior.identity_pair_generated, Algebra.identity_comp _, ?_⟩
        have hb := he.sound (Behavior.pairEnv (Algebra.denote .identity) (Algebra.denote .identity))
        intro hz
        rw [hz] at hb
        exact not_le_of_gt bot_lt_top hb
      | var v rest =>
        have hlt : cost < fuel := by
          rcases halt with hc | htop | hv
          · exact hc
          · cases htop
          · exact False.elim (ht hv)
        simp only [HeadResult.head, HeadResult.stack, List.append_nil] at hc
        obtain ⟨p, hp, hex, hpos⟩ := ih cost hlt (.var v) rest r sec hadm hc
        refine ⟨p, hp, hex, ?_⟩
        have hb := he.sound (Behavior.pairEnv p.1 p.2)
        intro hz
        apply hpos
        exact (hb.trans_eq hz).antisymm _root_.bot_le

theorem Completion.ADefinable_of_retraction_step (h : ResidualRetractionStep) : Completion.ADefinable :=
  Completion.ADefinable_of_state_reconstruction (states_of_retraction_step h)

end Hstar.Observation
