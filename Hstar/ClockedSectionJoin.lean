module

public import Hstar.JoinedHeadSpine
public import Hstar.CostDemand
import Hstar.BohmStrictness
import Hstar.BoundedHeadExact
import Hstar.ClockedProjection
import Hstar.EtaProjections
import Hstar.HeadSpineInversion
import Mathlib.Data.List.Forall2

/-!
# A smaller source computation after pulling back joined section results

The source need only be admissible. Identifying the two candidate heads
gives the argument bounds needed to replay a successful computation at
one of the joined inputs, at strictly smaller cost.
-/

@[expose] public section

namespace Hstar.Observation

def HeadExpr.join {α : Type} (a b : HeadExpr α) : HeadExpr α :=
  .app (.app (.const .j) a) b

theorem HeadExpr.eval_join {α : Type} (env : α → Behavior) (a b : HeadExpr α) :
    (a.join b).eval env = a.eval env ⊔ b.eval env := by
  change Algebra.app (Algebra.app (Algebra.denote .j) (a.eval env)) (b.eval env) = _
  exact Algebra.j_apply _ _

theorem HeadExpr.instantiate_join {α : Type} (env : α → Code) (a b : HeadExpr α) :
    (a.join b).instantiate env = Code.join (a.instantiate env) (b.instantiate env) := rfl

theorem joinedPending_values {α : Type} (n : Nat) (inputs : Fin n → α) (x y : α) :
    (Behavior.joinedPending n).map (Fin.snoc (Fin.snoc inputs x) y) = (List.ofFn inputs).reverse := by
  simp only [Behavior.joinedPending, List.map_map, Function.comp_def, Fin.snoc_castSucc]
  exact Behavior.etaPending_values n inputs x

theorem joined_spine_cost (fuel m : Nat) (t : HeadExpr (Fin (m + 2)))
    (stack : List (HeadExpr (Fin (m + 2))))
    (hbound : ∀ env : Fin (m + 2) → Behavior,
      t.evalStack env stack ≤
        Behavior.applyList (env (Fin.last m).castSucc) ((Behavior.joinedPending m).map env) ⊔
        Behavior.applyList (env (Fin.last (m + 1))) ((Behavior.joinedPending m).map env))
    (inputs : Fin m → Code) (x y : Code) (ys : List Code)
    (hargs : List.Forall₂ (CostDemand (fuel - 1)) (List.ofFn inputs).reverse ys)
    (hsource : Within fuel (t.instantiate (Fin.snoc (Fin.snoc inputs x) y))
      (stack.map (HeadExpr.instantiate (Fin.snoc (Fin.snoc inputs x) y)))) :
    ∃ k, k ≤ fuel ∧ (Within k x ys ∨ Within k y ys) ∧ ((∀ i, t ≠ .var i) → k < fuel) := by
  let codes : Fin (m + 2) → Code := Fin.snoc (Fin.snoc inputs x) y
  obtain ⟨result, cost, hr, hc, hcost, halt⟩ := headExplore.captures_full codes fuel t stack hsource
  have hsem (env : Fin (m + 2) → Behavior) :
      result.eval env ≤
        Behavior.applyList (env (Fin.last m).castSucc) ((Behavior.joinedPending m).map env) ⊔
        Behavior.applyList (env (Fin.last (m + 1))) ((Behavior.joinedPending m).map env) :=
    ((headExplore.sound fuel t stack result hr).sound env).trans (hbound env)
  cases result with
  | top =>
    have hb := hsem (fun _ => ⊥)
    change ⊤ ≤ Behavior.applyList ⊥ _ ⊔ Behavior.applyList ⊥ _ at hb
    rw [Behavior.applyList_bot, sup_idem] at hb
    exact False.elim (not_le_of_gt bot_lt_top hb)
  | var v args =>
    obtain ⟨hchoice, hrel⟩ := Behavior.joined_head_spine_inversion m v args hsem
    simp only [HeadResult.head, HeadResult.stack, List.append_nil] at hc
    have hargCost := uniform_args_cost (cost - 1) (unary_projection_cost (cost - 1))
      args (Behavior.joinedPending m) hrel codes
    rw [show (Behavior.joinedPending m).map codes = (List.ofFn inputs).reverse from
      joinedPending_values m inputs x y] at hargCost
    have hargs' := hargs.imp (fun _ _ hh => hh.antitone (Nat.sub_le_sub_right hcost 1))
    obtain ⟨k, hk, hh⟩ := (CostDemand.refl cost (codes v)).observe (CostDemand.list_trans hargCost hargs') hc
    refine ⟨k, hk.trans hcost, ?_, ?_⟩
    · rcases hchoice with hv | hv
      · left; simpa only [hv, codes, Fin.snoc_castSucc, Fin.snoc_last] using hh
      · right; simpa only [hv, codes, Fin.snoc_last] using hh
    · intro hnvar
      have hless : cost < fuel := by
        rcases halt with hlt | htop | ⟨i, hi⟩
        · exact hlt
        · cases htop
        · exact False.elim (hnvar i hi)
      exact hk.trans_lt hless

theorem admissible_join_section_head_cost (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    {fuel : Nat} {x y : Code} {args : List Code}
    (h : Within fuel r (Code.join (.app sec x) (.app sec y) :: args)) :
    ∃ k, k < fuel ∧ (Within k x args ∨ Within k y args) := by
  let m := args.length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) args rfl
  let t : HeadExpr (Fin (m + 2)) := .const r
  let stack : List (HeadExpr (Fin (m + 2))) :=
    (HeadExpr.join (.app (.const sec) (.var (Fin.last m).castSucc))
      (.app (.const sec) (.var (Fin.last (m + 1))))) :: (Behavior.joinedPending m).map HeadExpr.var
  have hb (env : Fin (m + 2) → Behavior) :
      t.evalStack env stack ≤
        Behavior.applyList (env (Fin.last m).castSucc) ((Behavior.joinedPending m).map env) ⊔
        Behavior.applyList (env (Fin.last (m + 1))) ((Behavior.joinedPending m).map env) := by
    let a := env (Fin.last m).castSucc
    let b := env (Fin.last (m + 1))
    have hs : Behavior.app (Behavior.ofCode sec) a ⊔ Behavior.app (Behavior.ofCode sec) b ≤
        Behavior.app (Behavior.ofCode sec) (a ⊔ b) :=
      sup_le (Behavior.app_mono le_rfl le_sup_left) (Behavior.app_mono le_rfl le_sup_right)
    have hc : Behavior.app (Behavior.ofCode r) (Behavior.app (Behavior.ofCode sec) (a ⊔ b)) ≤ a ⊔ b :=
      (Algebra.admissible_iff _ _).mp hadm _
    have hh := Behavior.applyList_mono ((Behavior.app_mono le_rfl hs).trans hc)
      ((Behavior.joinedPending m).map env)
    rw [Behavior.applyList_sup] at hh
    simpa only [t, stack, HeadExpr.evalStack, HeadExpr.eval_join, HeadExpr.eval, List.map_cons,
      List.map_map, Function.comp_def, Behavior.applyList, a, b] using hh
  have hs : stack.map (HeadExpr.instantiate (Fin.snoc (Fin.snoc inputs x) y)) =
      Code.join (.app sec x) (.app sec y) :: args := by
    simp only [stack, List.map_cons, List.map_map, Function.comp_def, HeadExpr.instantiate_join,
      HeadExpr.instantiate, Fin.snoc_castSucc, Fin.snoc_last]
    rw [joinedPending_values, hinputs]
  obtain ⟨k, _, hk, hless⟩ := joined_spine_cost fuel m t stack hb inputs x y args
    (by rw [hinputs]; exact CostDemand.list_refl _ _) (by rwa [hs])
  refine ⟨k, hless ?_, hk⟩
  intro i hi
  change (HeadExpr.const r : HeadExpr (Fin (m + 2))) = .var i at hi
  cases hi

end Hstar.Observation
