module

public import Hstar.Oracle.RankedQueries
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Substitution preserves the actual ranked programs

At each parameter the result of promotion or combination depends only
on the results of its arguments at that parameter. These are equalities
of completed programs, including on malformed challenges.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow.Basis (concrete push_at hd_pair tl_pair)
variable {f g u v x y : Completion}

theorem promote_congr (n : ℕ) (h : app f x = app g y) :
    app (promote n f) x = app (promote n g) y := by
  induction n generalizing f g x y with
  | zero =>
    apply ext_app
    intro w
    simp only [promote, Horn.curry_at, push_at, probe_at, hd_pair, tl_pair, k_apply, comp_apply, h]
  | succ n ih =>
    apply ext_app
    intro w
    rw [promote, promote, Horn.curry_at, Horn.curry_at]
    apply ih
    simp only [uncurryAt, subs_apply, comp_apply, hd_pair, tl_pair, h]

theorem combine_congr (n : ℕ) (b : Bool) (h : app f x = app g y) (k : app u x = app v y) :
    app (combine n b f u) x = app (combine n b g v) y := by
  induction n using Nat.strong_induction_on generalizing b f g u v x y with
  | h n ih =>
    match n, b with
    | 0, _ => simp only [combine, both, push_at, comp_apply, h, k]
    | 1, false =>
      apply ext_app
      intro w
      simp only [combine, bothOne, Horn.curry_at, both, checkTag, chooseBranch, push_at, comp_apply,
        subs_apply, hd_pair, tl_pair, k_apply, h, k]
    | n + 1, true | n + 2, false =>
      apply ext_app
      intro w
      conv_lhs => rw [combine, Horn.curry_at]
      conv_rhs => rw [combine, Horn.curry_at]
      apply ih _ (by omega)
      all_goals simp only [uncurryAt, subs_apply, comp_apply, hd_pair, tl_pair, h, k]

namespace Query

theorem pad_congr (k n : ℕ) (h : app f x = app g y) :
    app (pad k n f) x = app (pad k n g) y := by
  induction k generalizing n f g with
  | zero => exact h
  | succ k ih => exact ih _ (promote_congr n h)

theorem meet_congr {p p' q q' : Query} (hp : p.rank = p'.rank) (hq : q.rank = q'.rank)
    (h : app p.body x = app p'.body y) (k : app q.body x = app q'.body y) :
    app (p.meet q).body x = app (p'.meet q').body y := by
  simp only [meet, atRank, hp, hq]
  exact combine_congr _ _ (pad_congr _ _ h) (pad_congr _ _ k)

private theorem eq_of_body {p q : Query} (h : p.rank = q.rank)
    (e : ∀ x, app p.body x = app q.body x) : p = q := by
  cases p
  cases q
  exact congrArg₂ Query.mk h (ext_app e)

theorem pull_pull (p : Query) (f g : Completion) :
    (p.pull f).pull g = p.pull (comp f g) := by
  apply eq_of_body
  · rfl
  intro a
  simp only [pull, comp_apply]

theorem eq_pull (f g t : Completion) :
    (eq f g).pull t = eq (comp f t) (comp g t) := by
  apply eq_of_body
  · rfl
  intro a
  simp only [eq, pull, comp_apply, push_at]

theorem meet_pull (p q : Query) (t : Completion) :
    (p.meet q).pull t = (p.pull t).meet (q.pull t) := by
  apply eq_of_body
  · rfl
  intro a
  change app (comp _ _) _ = _
  rw [comp_apply]
  apply meet_congr
  · rfl
  · rfl
  · exact (comp_apply _ _ _).symm
  exact (comp_apply _ _ _).symm

theorem imp_pull (p q : Query) (t : Completion) :
    (p.imp q).pull t = (p.pull t).imp (q.pull t) := by
  apply eq_of_body
  · rfl
  intro a
  simp only [imp, neg, pull, atRank, comp_apply]
  apply combine_congr
  · apply pad_congr
    simp only [comp_apply]
  exact pad_congr _ _ (comp_apply _ _ _).symm

theorem all_pull (p : Query) (t : Completion) :
    p.all.pull t = (p.pull (concrete.lift t)).all := by
  apply eq_of_body
  · rfl
  intro a
  apply ext_app
  intro w
  simp only [all, exclude, pull, neg, comp_apply, Horn.curry_at, push_at, hd_pair, tl_pair,
    Shallow.Basis.lift, show concrete.dot = comp from rfl]

private theorem exclude_pull {p q : Query} {t : Completion} (h : p.rank = q.rank)
    (eqn : ∀ i w, app p.body (pair (app t i) w) = app q.body (pair i w)) :
    p.exclude.pull t = q.exclude := by
  apply eq_of_body
  · exact congrArg Nat.succ h
  intro i
  apply ext_app
  intro w
  rw [show (p.exclude.pull t).body = comp p.exclude.body t from rfl, comp_apply]
  simp only [exclude, Horn.curry_at, eqn]

private theorem exclude_meet_pull (p q a : Query) (t : Completion)
    (r : p.rank = q.rank)
    (ha : ∀ i j w, app a.body (pair i w) = app a.body (pair j w))
    (hu : ∀ i w, app p.body (pair (app t i) w) = app q.body (pair i w)) :
    (a.meet p).exclude.pull t = (a.meet q).exclude := by
  apply exclude_pull
  · exact congrArg (max a.rank) r
  intro i w
  exact meet_congr (p := a) (p' := a) rfl r (ha _ _ _) (hu i w)

private theorem challenge_at (p : Query) (u x : Completion) :
    app (p.neg.pull u).body x = app (embed (Algebra.denote Term.k)) (app p.body (app u x)) := by
  simp only [neg, pull, comp_apply]

private theorem challenge_pull (p : Query) (t u : Completion)
    (hu : ∀ i w, app u (pair (app t i) w) = app (concrete.lift t) (app u (pair i w)))
    (i w : Completion) :
    app (p.neg.pull u).body (pair (app t i) w) =
      app ((p.pull (concrete.lift t)).neg.pull u).body (pair i w) := by
  rw [challenge_at, challenge_at, hu]
  exact congrArg _ (comp_apply _ _ _).symm

theorem over_pull (p : Query) (e t : Completion) :
    (p.over e).pull t = (p.pull (concrete.lift t)).over e := by
  unfold over
  apply exclude_meet_pull
  · rfl
  · intro i j w
    simp only [eq, push_at, comp_apply, tl_pair]
  apply challenge_pull
  intro i w
  simp only [push_at, comp_apply, hd_pair, tl_pair, Shallow.Basis.lift,
    show concrete.dot = comp from rfl]

end Query
end Hstar.Observation.Completion.Reflection
