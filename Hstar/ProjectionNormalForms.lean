module

public import Hstar.EtaProjections
public import Hstar.BohmEta
public import Hstar.HeadReadback
import Hstar.BohmStrictness
import Mathlib.Data.Fin.SuccPred

/-!
# Finite normal forms for hereditary eta cuts

A finite projection built from BOT, I, joins, and arrows acts effectively
on finite normal trees. The construction also handles a projected variable
at the head of a spine. It is structural in the projection and then in the
source tree; no general untyped normalization procedure is used.

This normalizes an individual masked component. Normalization of the
composition of two masked components is a separate, open obligation.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

namespace BohmArgs

def append {n : Nat} : BohmArgs n → BohmArgs n → BohmArgs n
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (append xs ys)

theorem values_append {n : Nat} (xs ys : BohmArgs n) (env : Fin n → Behavior) :
    (xs.append ys).values env = xs.values env ++ ys.values env := by
  cases xs with
  | nil => rfl
  | cons x xs => exact congrArg (List.cons (x.denote env)) (values_append xs ys env)

theorem values_snoc {n : Nat} (xs : BohmArgs n) (x : Bohm n) (env : Fin n → Behavior) :
    (xs.snoc x).values env = xs.values env ++ [x.denote env] := by
  cases xs with
  | nil => rfl
  | cons y ys => exact congrArg (List.cons (y.denote env)) (values_snoc ys x env)

end BohmArgs

/-- Both operations return finite normal syntax, with equality uniform in
all free-variable assignments. `spine` retains one neutral head variable. -/
structure ProjectionNormalizer (p : EtaProjection) where
  cut : {n : Nat} → Bohm n → Bohm n
  spine : {n : Nat} → Fin n → BohmArgs n → BohmArgs n → Bohm n
  cut_correct : ∀ {n : Nat} (t : Bohm n) (env : Fin n → Behavior),
    (cut t).denote env = Observation.Behavior.app p.denote (t.denote env)
  spine_correct : ∀ {n : Nat} (v : Fin n) (before after : BohmArgs n)
      (env : Fin n → Behavior),
    (spine v before after).denote env =
      Observation.Behavior.applyList
        (Observation.Behavior.app p.denote
          (Observation.Behavior.applyList (env v) (before.values env))) (after.values env)

/-- Static compilation of the finite projection syntax into the original
SKJ basis; this is independent of the normal-form procedure. -/
def EtaProjection.compile : EtaProjection → Term
  | .bot => .bottom
  | .identity => .identity
  | .join a b => .join a.compile b.compile
  | .arrow a b => .comp (.app .b b.compile) (.app .cb a.compile)

theorem EtaProjection.denote_compile (p : EtaProjection) :
    (Algebra.denote p.compile : Behavior) = p.denote := by
  induction p with
  | bot => exact Observation.Behavior.denote_bottom
  | identity => rfl
  | join a b ha hb =>
    change Algebra.app (Algebra.app (Algebra.denote .j) (Algebra.denote a.compile)) (Algebra.denote b.compile) = _
    rw [Algebra.j_apply, ha, hb]
    rfl
  | arrow a b ha hb =>
    change Algebra.comp (Observation.Behavior.app (Algebra.denote .b) (Algebra.denote b.compile))
      (Observation.Behavior.app (Algebra.denote .cb) (Algebra.denote a.compile)) = _
    rw [ha, hb]
    rfl

namespace ProjectionNormalizer

mutual

def maskVar {p : EtaProjection} (norm : ProjectionNormalizer p) {n : Nat}
    (v : Fin n) : Bohm n → Bohm n
  | .bot => .bot
  | .top => .top
  | .join a b => .join (maskVar norm v a) (maskVar norm v b)
  | .lam b => .lam (maskVar norm v.succ b)
  | .kon b => .kon (maskVar norm v b)
  | .head w xs =>
    if w = v then norm.spine w .nil (maskArgs norm v xs)
    else .head w (maskArgs norm v xs)

def maskArgs {p : EtaProjection} (norm : ProjectionNormalizer p) {n : Nat}
    (v : Fin n) : BohmArgs n → BohmArgs n
  | .nil => .nil
  | .cons x xs => .cons (maskVar norm v x) (maskArgs norm v xs)

end

mutual

theorem maskVar_correct {p : EtaProjection} (norm : ProjectionNormalizer p) {n : Nat}
    (v : Fin n) (t : Bohm n) (env : Fin n → Behavior) :
    (norm.maskVar v t).denote env =
      t.denote (Function.update env v (Observation.Behavior.app p.denote (env v))) := by
  cases t with
  | bot => rfl
  | top => rfl
  | join a b =>
    simp only [maskVar, Bohm.denote_join, maskVar_correct norm v a,
      maskVar_correct norm v b]
  | kon b =>
    apply Observation.Behavior.ext
    intro x
    simp only [maskVar, Bohm.denote_kon_apply, maskVar_correct norm v b]
  | lam b =>
    apply Observation.Behavior.ext
    intro x
    simp only [maskVar, Bohm.denote_lam_apply, maskVar_correct norm v.succ b]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Ne.symm (Fin.succ_ne_zero v)]
    · simp [Function.update_apply, Fin.succ_inj]
  | head w xs =>
    by_cases hw : w = v
    · subst w
      simp only [maskVar, ite_true, norm.spine_correct, BohmArgs.values,
        Observation.Behavior.applyList, maskArgs_correct norm v xs env, Bohm.denote_head_values]
      simp
    · simp only [maskVar, ite_eq_right (by exact hw), Bohm.denote_head_values,
        maskArgs_correct norm v xs env]
      simp [hw]

theorem maskArgs_correct {p : EtaProjection} (norm : ProjectionNormalizer p) {n : Nat}
    (v : Fin n) (xs : BohmArgs n) (env : Fin n → Behavior) :
    (norm.maskArgs v xs).values env =
      xs.values (Function.update env v (Observation.Behavior.app p.denote (env v))) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [maskArgs, BohmArgs.values, maskVar_correct norm v x,
      maskArgs_correct norm v xs]

end

def arrowCut {a b : EtaProjection} (na : ProjectionNormalizer a)
    (nb : ProjectionNormalizer b) {n : Nat} (t : Bohm n) : Bohm n :=
  .lam (nb.cut (na.maskVar 0 ((t.rename Fin.succ).appVar 0)))

theorem arrowCut_correct {a b : EtaProjection} (na : ProjectionNormalizer a)
    (nb : ProjectionNormalizer b) {n : Nat} (t : Bohm n) (env : Fin n → Behavior) :
    (arrowCut na nb t).denote env =
      Observation.Behavior.app (.arrow a b : EtaProjection).denote (t.denote env) := by
  apply Observation.Behavior.ext
  intro x
  rw [arrowCut, Bohm.denote_lam_apply, nb.cut_correct, maskVar_correct,
    Bohm.denote_appVar, Bohm.denote_rename]
  have he : Function.update (fun i : Fin (n + 1) => (Fin.cases x env i : Behavior)) 0
      (Observation.Behavior.app a.denote x) =
      (fun i : Fin (n + 1) => (Fin.cases (Observation.Behavior.app a.denote x) env i : Behavior)) := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp [Fin.succ_ne_zero]) i
  simp only [Fin.cases_zero]
  rw [he]
  simp only [Fin.cases_zero, Fin.cases_succ]
  exact (Observation.Behavior.projectionArrow_apply a.denote b.denote (t.denote env) x).symm

end ProjectionNormalizer

/-- A terminating normalizer for the action of every finite eta projection. -/
def EtaProjection.normalizer : (p : EtaProjection) → ProjectionNormalizer p
  | .bot => {
      cut := fun _ => .bot
      spine := fun _ _ _ => .bot
      cut_correct := by
        intro n t env
        rw [Bohm.denote_bot]
        exact (Observation.Behavior.bot_apply _).symm
      spine_correct := by
        intro n v before after env
        simp only [Bohm.denote_bot, EtaProjection.denote,
          Observation.Behavior.bot_apply, Observation.Behavior.applyList_bot] }
  | .identity => {
      cut := fun t => t
      spine := fun v before after => .head v (before.append after)
      cut_correct := by
        intro n t env
        exact (Observation.Behavior.identity_apply _).symm
      spine_correct := by
        intro n v before after env
        rw [Bohm.denote_head_values, BohmArgs.values_append,
          Observation.Behavior.applyList_append]
        exact congrArg (fun f => Observation.Behavior.applyList f (after.values env))
          (Observation.Behavior.identity_apply _).symm }
  | .join a b => {
      cut := fun t => .join (a.normalizer.cut t) (b.normalizer.cut t)
      spine := fun v before after =>
        .join (a.normalizer.spine v before after) (b.normalizer.spine v before after)
      cut_correct := by
        intro n t env
        rw [Bohm.denote_join, a.normalizer.cut_correct, b.normalizer.cut_correct]
        exact (Observation.Behavior.sup_app _ _ _).symm
      spine_correct := by
        intro n v before after env
        rw [Bohm.denote_join, a.normalizer.spine_correct, b.normalizer.spine_correct]
        simp only [EtaProjection.denote, Observation.Behavior.sup_app,
          Observation.Behavior.applyList_sup] }
  | .arrow a b => {
      cut := ProjectionNormalizer.arrowCut a.normalizer b.normalizer
      spine := fun v before after => match after with
        | .nil => ProjectionNormalizer.arrowCut a.normalizer b.normalizer (.head v before)
        | .cons x xs => b.normalizer.spine v (before.snoc (a.normalizer.cut x)) xs
      cut_correct := ProjectionNormalizer.arrowCut_correct a.normalizer b.normalizer
      spine_correct := by
        intro n v before after env
        cases after with
        | nil =>
          simpa only [BohmArgs.values, Observation.Behavior.applyList, Bohm.denote_head_values]
            using ProjectionNormalizer.arrowCut_correct a.normalizer b.normalizer (.head v before) env
        | cons x xs =>
          rw [b.normalizer.spine_correct, BohmArgs.values_snoc, a.normalizer.cut_correct,
            Observation.Behavior.applyList_append]
          change Observation.Behavior.applyList
              (Observation.Behavior.app b.denote
                (Observation.Behavior.app
                  (Observation.Behavior.applyList (env v) (before.values env))
                  (Observation.Behavior.app a.denote (x.denote env)))) (xs.values env) = _
          rw [← Observation.Behavior.projectionArrow_apply]
          rfl }

end Hstar
