module

public import Hstar.Pair.HeadState
public import Hstar.Clocked.SectionJoin
import Hstar.Eta.Projections

/-! A correlated reconstruction step for joined section outputs. -/

@[expose] public section

namespace Hstar.Observation

private theorem join_sections_target {p : Behavior.PairData} (hp : Behavior.GeneratedPair p)
    (he : Algebra.comp p.1 p.2 = Algebra.denote .identity)
    (x y : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2)))
    (hpos : x.evalStack (Behavior.pairEnv p.1 p.2) args ≠ ⊥ ∨
      y.evalStack (Behavior.pairEnv p.1 p.2) args ≠ ⊥) :
    (HeadExpr.var 1).evalStack (Behavior.pairEnv p.1 p.2)
      ((HeadExpr.join (.app (.var 0) x) (.app (.var 0) y)) :: args) ≠ ⊥ := by
  change Behavior.applyList p.1
    ((HeadExpr.join (.app (.var 0) x) (.app (.var 0) y)).eval (Behavior.pairEnv p.1 p.2) ::
      args.map (HeadExpr.eval (Behavior.pairEnv p.1 p.2))) ≠ ⊥
  rw [Behavior.applyList, HeadExpr.eval_join]
  change Behavior.applyList (Behavior.app p.1
    (Behavior.app p.2 (x.eval (Behavior.pairEnv p.1 p.2)) ⊔
      Behavior.app p.2 (y.eval (Behavior.pairEnv p.1 p.2))))
      (args.map (HeadExpr.eval (Behavior.pairEnv p.1 p.2))) ≠ ⊥
  rw [← hp.preservesJoin.2]
  have hc := congrArg (fun f : Behavior => Behavior.app f
    (x.eval (Behavior.pairEnv p.1 p.2) ⊔ y.eval (Behavior.pairEnv p.1 p.2))) he
  rw [Behavior.comp_apply, Behavior.identity_apply] at hc
  rw [hc, Behavior.applyList_sup]
  intro hz
  rcases hpos with hx | hy
  · exact hx ((le_sup_left.trans_eq hz).antisymm _root_.bot_le)
  · exact hy ((le_sup_right.trans_eq hz).antisymm _root_.bot_le)

/-- Select the successful pulled-back branch by its smaller source computation,
then restore the entire join at the same exact generated pair. -/
theorem reconstruct_join_sections (fuel : Nat)
    (ih : ∀ k, k < fuel → ExactStateReconstruction k)
    (x y : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2))) (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    (hsource : Within fuel r
      (Code.join (.app sec (x.instantiate (pairCodeEnv r sec))) (.app sec (y.instantiate (pairCodeEnv r sec))) ::
        args.map (HeadExpr.instantiate (pairCodeEnv r sec)))) :
    ∃ p : Behavior.PairData, Behavior.GeneratedPair p ∧
      Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      (HeadExpr.var 1).evalStack (Behavior.pairEnv p.1 p.2)
        ((HeadExpr.join (.app (.var 0) x) (.app (.var 0) y)) :: args) ≠ ⊥ := by
  obtain ⟨k, hk, hs⟩ := admissible_join_section_head_cost r sec hadm hsource
  rcases hs with hx | hy
  · obtain ⟨p, hp, he, hh⟩ := ih k hk x args r sec hadm hx
    exact ⟨p, hp, he, join_sections_target hp he x y args (Or.inl hh)⟩
  · obtain ⟨p, hp, he, hh⟩ := ih k hk y args r sec hadm hy
    exact ⟨p, hp, he, join_sections_target hp he x y args (Or.inr hh)⟩

end Hstar.Observation
