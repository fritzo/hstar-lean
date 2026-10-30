module

public import Hstar.PairHeadState
public import Hstar.PairHeadJoin

/-!
# Reconstruction by successful source computation length

Symbolic head capture discharges ordinary computation, and exact
cancellation handles R (S x) and R (S x ⊔ S y) with any pending arguments. The remaining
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
    (∀ x, a ≠ .app (.var 0) x) →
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
          · by_cases hs : ∃ x, a = .app (.var 0) x
            · obtain ⟨x, rfl⟩ := hs
              change Within fuel r (.app sec (x.instantiate (pairCodeEnv r sec)) ::
                args.map (HeadExpr.instantiate (pairCodeEnv r sec))) at hsource
              obtain ⟨k, hk, hh⟩ := admissible_cancel_head_cost r sec hadm hsource
              obtain ⟨p, hp, he, hpos⟩ := ih k hk x args r sec hadm hh
              refine ⟨p, hp, he, ?_⟩
              change Behavior.applyList (Behavior.app p.1
                (Behavior.app p.2 (x.eval (Behavior.pairEnv p.1 p.2))))
                  (args.map (HeadExpr.eval (Behavior.pairEnv p.1 p.2))) ≠ ⊥
              have hcancel := congrArg (fun f : Behavior => Behavior.app f
                (x.eval (Behavior.pairEnv p.1 p.2))) he
              rw [Behavior.comp_apply, Behavior.identity_apply] at hcancel
              rw [hcancel]
              exact hpos
            · by_cases hj : ∃ x y, a = HeadExpr.join (.app (.var 0) x) (.app (.var 0) y)
              · obtain ⟨x, y, rfl⟩ := hj
                exact reconstruct_join_sections fuel ih x y args r sec hadm hsource
              · apply hstep fuel ih a args r sec hadm ha ?_ ?_ hsource
                · intro x hx
                  exact hs ⟨x, hx⟩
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
