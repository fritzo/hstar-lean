module

public import Hstar.GenericABind.Assigned
import Hstar.GenericABind.Approximation
import Hstar.GenericABind.Soundness

/-! Extended contextual comparisons obtained from the dynamic
dominance premise. The concrete observation retains one assignment
through the entire closing context. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

def SemanticLess {n : Nat} (t u : Expr n) : Prop :=
  ∀ (atoms : Atom → Behavior),
    (∀ a, Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) →
    ∀ env : Fin n → Behavior, t.denote atoms env ≤ u.denote atoms env

theorem Context.denote_fill_mono {n m : Nat} (c : Context n m) {t u : Expr n}
    (atoms : Atom → Behavior) (h : ∀ env, t.denote atoms env ≤ u.denote atoms env)
    (env : Fin m → Behavior) : (c.fill t).denote atoms env ≤ (c.fill u).denote atoms env := by
  induction c with
  | hole => exact h env
  | appLeft c x ih =>
    simp only [Context.fill, Expr.denote_app]
    exact app_mono (ih env) le_rfl
  | appRight f c ih =>
    simp only [Context.fill, Expr.denote_app]
    exact app_mono le_rfl (ih env)
  | joinLeft c x ih =>
    simp only [Context.fill, Expr.denote_join]
    exact sup_le_sup (ih env) le_rfl
  | joinRight f c ih =>
    simp only [Context.fill, Expr.denote_join]
    exact sup_le_sup le_rfl (ih env)
  | lam c ih =>
    simp only [Context.fill]
    apply Algebra.le_of_app_le
    intro x
    change app ((c.fill t).lam.denote atoms env) x ≤ app ((c.fill u).lam.denote atoms env) x
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply]
    exact ih _
  | bind c ih =>
    simp only [Context.fill, Expr.denote_bind]
    apply app_mono le_rfl
    apply Algebra.le_of_app_le
    intro r
    apply Algebra.le_of_app_le
    intro s
    change app (app ((c.fill t).lam.lam.denote atoms env) r) s ≤
      app (app ((c.fill u).lam.lam.denote atoms env) r) s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply]
    exact ih _

theorem less_of_enlarged_realizations (dom : AssignedDominance) {n : Nat} {t u : Expr n}
    (lower : Nat) (extra : Nat → Tests) (safe : ∀ b, lower ≤ b → (extra b).Safe b)
    (h : ∀ budget (ts : Tests), lower ≤ budget → (ts ++ extra budget).Safe budget →
      ∀ env : Fin n → Behavior,
        let atoms := atomValue budget ((ts ++ extra budget).realize budget) (fun _ => false)
        t.denote atoms env ≤ u.denote atoms env) : Less t u := by
  rintro c ⟨last, head, run⟩
  obtain ⟨budget, ts, hb, hs, hpos⟩ := run.realized_with (fun _ _ h => pair_le_aConstructor h) (LiveAt.of_bound le_rfl) (.nil _)
    lower extra safe
  let atoms := atomValue budget ((ts ++ extra budget).realize budget) (fun _ => false)
  have hexact (a : Nat) : Algebra.comp (atoms (.retract a)) (atoms (.sec a)) =
      Algebra.denote .identity := (ts ++ extra budget).realize_exact hs a
  have hnonzero : (c.fill u).evalClosed atoms ≠ ⊥ := by
    intro hz
    apply hpos
    change (c.fill t).evalClosed atoms = ⊥
    have hle := c.denote_fill_mono atoms (h budget ts hb hs) Fin.elim0
    exact (hle.trans_eq hz).antisymm _root_.bot_le
  exact concrete_to_generic_of_assigned_dominance dom (LiveAt.of_bound le_rfl) atoms
    (fun a _ => (hexact a).le) hnonzero

theorem less_of_realized_assignments (dom : AssignedDominance) {n : Nat} {t u : Expr n}
    (h : ∀ budget (ts : Tests), ts.Safe budget →
      ∀ env : Fin n → Behavior,
        t.denote (atomValue budget (ts.realize budget) (fun _ => false)) env ≤
          u.denote (atomValue budget (ts.realize budget) (fun _ => false)) env) : Less t u := by
  apply less_of_enlarged_realizations dom 0 (fun _ => []) (fun b _ => Tests.safe_nil b)
  intro b ts _ hs env
  simp only [List.append_nil] at hs ⊢
  exact h b ts hs env

theorem less_of_exact_assignment (dom : AssignedDominance) {n : Nat} {t u : Expr n}
    (h : ∀ (atoms : Atom → Behavior),
      (∀ a, Algebra.comp (atoms (.retract a)) (atoms (.sec a)) = Algebra.denote .identity) →
      ∀ env : Fin n → Behavior, t.denote atoms env ≤ u.denote atoms env) : Less t u :=
  less_of_realized_assignments dom (fun budget ts hs =>
    h (atomValue budget (ts.realize budget) (fun _ => false)) (ts.realize_exact hs))

theorem SemanticLess.less_of_assigned_dominance (dom : AssignedDominance)
    {n : Nat} {t u : Expr n} (h : SemanticLess t u) : Less t u :=
  less_of_exact_assignment dom (fun atoms he => h atoms (fun a => (he a).le))

theorem code_order_preserves_of_assigned_dominance (dom : AssignedDominance) {m n : Code}
    (h : Observation.Less m n) : Less (n := 0) (.code m) (.code n) := by
  apply SemanticLess.less_of_assigned_dominance dom
  intro atoms _ env
  simpa only [Expr.denote_code] using (show ofCode m ≤ ofCode n from h)

theorem fold_apps_denote (t : Expr 0) (args : List Code) (atoms : Atom → Behavior) :
    ((args.map Expr.code).foldl Expr.app t).evalClosed atoms =
      applyList (t.evalClosed atoms) (args.map ofCode) := by
  induction args generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ih, applyList]
    simp only [Expr.evalClosed, Expr.denote_app, Expr.denote_code]

theorem fold_apps_nameBound (t : Expr 0) (args : List Code) :
    ((args.map Expr.code).foldl Expr.app t).nameBound = t.nameBound := by
  induction args generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ih, Expr.nameBound, Nat.max_zero]

private theorem semanticLess_of_closedApplicativeLess (dom : AssignedDominance) {x y : Expr 0}
    (hy : y.nameBound = 0) (h : ClosedApplicativeLess x y) : SemanticLess x y := by
  intro atoms hadm env
  have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  apply (traces_le_iff _ _).mp
  intro args hargs
  let xs : List (Expr 0) := args.map Expr.code
  have hb : (xs.foldl Expr.app x).evalClosed atoms ≠ ⊥ := by
    rw [fold_apps_denote]
    exact (trace_iff_applyList_ne_bot _ _).mp hargs
  have hr : Observes (xs.foldl Expr.app x) :=
    concrete_to_generic_of_assigned_dominance dom (LiveAt.of_bound le_rfl) atoms
      (fun a _ => hadm a) hb
  have ht : ∀ a ∈ xs, Expr.nameBound a = 0 := by
    intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl
  have hz := observes_concrete ((fold_apps_nameBound y args).trans hy) (h xs ht hr) atoms
  rw [fold_apps_denote] at hz
  exact (trace_iff_applyList_ne_bot _ _).mpr hz

theorem closed_context_lemma_of_assigned_dominance (dom : AssignedDominance) {x y : Expr 0}
    (hy : y.nameBound = 0) (h : ClosedApplicativeLess x y) : Less x y :=
  (semanticLess_of_closedApplicativeLess dom hy h).less_of_assigned_dominance dom

/-- A contextual bound by a closed term without live names holds under every
admissible assignment of the source's live pairs. -/
theorem Less.semanticLess_of_nameBound_zero (dom : AssignedDominance) {x y : Expr 0}
    (h : Less x y) (hy : y.nameBound = 0) : SemanticLess x y :=
  semanticLess_of_closedApplicativeLess dom hy (fun args _ => h.applicative args)

end Hstar.GenericABind
