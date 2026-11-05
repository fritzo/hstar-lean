module

public import Hstar.HeadExposure
public import Hstar.SemiSeparation
import Hstar.HeadReadback

/-!
# Bubbling errors through finite eta patterns

At a correct eta head, keep one failing argument and replace the other
arguments by BOT. Two insertion operations add the ignored positions.
Existing generated conjugations undo each insertion, so all finite error
patterns have a generated clash certificate.
-/

@[expose] public section

namespace Hstar

namespace Term

def etaBefore (g : Term) : Term := .comp .k (.comp g .push)
def etaAfter (g : Term) : Term := .comp (.app .b .k) (.comp g (.app .b .push))

end Term

inductive EtaError where
  | top : EtaError
  | child : Nat → Nat → EtaError → EtaError
  deriving Repr, DecidableEq

def EtaError.compile : EtaError → Term
  | .top => .top
  | .child i j e => (Term.etaBefore)^[i] ((Term.etaAfter)^[j] (.app .cb e.compile))

namespace Observation.Behavior

open scoped Algebra

def etaBefore (g : Behavior) : Behavior := Algebra.comp raise (Algebra.comp g push)
def etaAfter (g : Behavior) : Behavior :=
  Algebra.comp (app (Algebra.denote .b) raise)
    (Algebra.comp g (app (Algebra.denote .b) push))

theorem etaBefore_at (g f x : Behavior) :
    app (app (etaBefore g) f) x = app g (app f ⊥) := by
  rw [etaBefore, comp_apply, comp_apply]
  change app (app (Algebra.denote .k) (app g (app push f))) x = _
  rw [k_apply, push_apply]

theorem etaAfter_at (g f x y : Behavior) :
    app (app (app (etaAfter g) f) x) y =
      app (app g (app (app (Algebra.denote .b) push) f)) x := by
  rw [etaAfter, comp_apply, comp_apply]
  change Algebra.denote .b ⬝ raise ⬝
    app g (app (app (Algebra.denote .b) push) f) ⬝ x ⬝ y = _
  rw [Algebra.b_apply]
  exact k_apply _ _

theorem etaBefore_checked (g : Behavior) : pairConjugate (lower, raise) (etaBefore g) = g := by
  apply ext
  intro x
  rw [pairConjugate, comp_apply, comp_apply, etaBefore, comp_apply, comp_apply,
    push_raise, lower_raise]

private theorem post_roundtrip (r t : Behavior)
    (h : ∀ x, app r (app t x) = x) (f : Behavior) :
    app (app (Algebra.denote .b) r) (app (app (Algebra.denote .b) t) f) = f := by
  apply ext
  intro x
  change Algebra.denote .b ⬝ r ⬝ (Algebra.denote .b ⬝ t ⬝ f) ⬝ x = _
  rw [Algebra.b_apply, Algebra.b_apply]
  exact h _

theorem etaAfter_checked (g : Behavior) :
    pairConjugate (postPair (lower, raise)) (etaAfter g) = g := by
  apply ext
  intro f
  rw [pairConjugate, comp_apply, comp_apply]
  change app (app (Algebra.denote .b) lower)
    (app (etaAfter g) (app (app (Algebra.denote .b) raise) f)) = app g f
  rw [etaAfter, comp_apply, comp_apply,
    post_roundtrip push raise push_raise, post_roundtrip lower raise lower_raise]

theorem GeneratedClash.etaBefore {g : Behavior} (h : GeneratedClash g) :
    GeneratedClash (etaBefore g) :=
  GeneratedClash.of_conjugate lower_raise_generated (by rw [etaBefore_checked]; exact h)

theorem GeneratedClash.etaAfter {g : Behavior} (h : GeneratedClash g) :
    GeneratedClash (etaAfter g) :=
  GeneratedClash.of_conjugate lower_raise_generated.post (by rw [etaAfter_checked]; exact h)

theorem GeneratedClash.iterate_etaBefore {g : Behavior} (h : GeneratedClash g) (n : Nat) :
    GeneratedClash ((Behavior.etaBefore)^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.etaBefore

theorem GeneratedClash.iterate_etaAfter {g : Behavior} (h : GeneratedClash g) (n : Nat) :
    GeneratedClash ((Behavior.etaAfter)^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.etaAfter

def etaError : EtaError → Behavior
  | .top => ⊤
  | .child i j e => (etaBefore)^[i] ((etaAfter)^[j] (app (Algebra.denote .cb) (etaError e)))

theorem etaError_generatedClash (e : EtaError) : GeneratedClash (etaError e) := by
  induction e with
  | top =>
    have hi : GeneratedPair ((Algebra.denote .identity : Behavior), Algebra.denote .identity) := by
      apply GeneratedPair.seed
      simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inl trivial
    refine ⟨_, hi, ?_⟩
    simp only [etaError, pairConjugate, Algebra.identity_comp]
    apply ext
    intro x
    rw [comp_apply, top_apply, top_apply]
  | child i j e ih =>
    exact ((ih.pre).iterate_etaAfter j).iterate_etaBefore i

theorem etaBefore_iterate_apply (g f : Behavior) (n : Nat) (xs : List Behavior)
    (hlen : xs.length = n) :
    applyList (app ((etaBefore)^[n] g) f) xs =
      app g (applyList f (List.replicate n ⊥)) := by
  induction n generalizing f xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hlen
    subst xs
    rfl
  | succ n ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs =>
      rw [Function.iterate_succ_apply', applyList, etaBefore_at,
        ih _ xs (Nat.succ.inj hlen)]
      rfl

theorem etaAfter_iterate_apply (g f x : Behavior) (n : Nat) (ys : List Behavior)
    (hlen : ys.length = n) :
    applyList (app (app ((etaAfter)^[n] g) f) x) ys =
      app (app g ((app (app (Algebra.denote .b) push))^[n] f)) x := by
  induction n generalizing f ys with
  | zero =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen
    subst ys
    rfl
  | succ n ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      rw [Function.iterate_succ_apply', applyList, etaAfter_at,
        ih _ ys (Nat.succ.inj hlen), Function.iterate_succ_apply]

private theorem push_iterate (f : Behavior) (n : Nat) :
    (app push)^[n] f = applyList f (List.replicate n ⊥) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, applyList, push_apply]
    exact ih _

private theorem post_push_iterate (f x : Behavior) (n : Nat) :
    app ((app (app (Algebra.denote .b) push))^[n] f) x =
      applyList (app f x) (List.replicate n ⊥) := by
  have h : ∀ n, app ((app (app (Algebra.denote .b) push))^[n] f) x =
      (app push)^[n] (app f x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change Algebra.denote .b ⬝ push ⬝ ((app (app (Algebra.denote .b) push))^[n] f) ⬝ x = _
      rw [Algebra.b_apply]
      change app push (app ((app (app (Algebra.denote .b) push))^[n] f) x) = _
      rw [ih, Function.iterate_succ_apply']
  rw [h, push_iterate]

/-- The child pattern has BOT in every argument except the selected one. -/
theorem etaError_child_apply (e : EtaError) (i j : Nat) (f x : Behavior)
    (xs ys : List Behavior) (hx : xs.length = i) (hy : ys.length = j) :
    applyList (app (etaError (.child i j e)) f) (xs ++ x :: ys) =
      applyList (app (applyList f (List.replicate i ⊥)) (app (etaError e) x))
        (List.replicate j ⊥) := by
  rw [applyList_append]
  change applyList
    (applyList (app ((etaBefore)^[i] ((etaAfter)^[j]
      (app (Algebra.denote .cb) (etaError e)))) f) xs) (x :: ys) = _
  rw [etaBefore_iterate_apply _ _ _ _ hx, applyList, etaAfter_iterate_apply _ _ _ _ _ hy]
  change Algebra.denote .cb ⬝ etaError e ⬝
    ((app (app (Algebra.denote .b) push))^[j]
      (applyList f (List.replicate i ⊥))) ⬝ x = _
  rw [Algebra.cb_apply]
  exact post_push_iterate _ _ _

private theorem denote_etaBefore_iterate (n : Nat) (t : Term) :
    (Algebra.denote ((Term.etaBefore)^[n] t) : Behavior) =
      (etaBefore)^[n] (Algebra.denote t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change etaBefore (Algebra.denote ((Term.etaBefore)^[n] t)) = _
    rw [ih]

private theorem denote_etaAfter_iterate (n : Nat) (t : Term) :
    (Algebra.denote ((Term.etaAfter)^[n] t) : Behavior) =
      (etaAfter)^[n] (Algebra.denote t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change etaAfter (Algebra.denote ((Term.etaAfter)^[n] t)) = _
    rw [ih]

theorem denote_etaError (e : EtaError) :
    (Algebra.denote e.compile : Behavior) = etaError e := by
  induction e with
  | top => exact denote_top
  | child i j e ih =>
    change Algebra.denote ((Term.etaBefore)^[i]
      ((Term.etaAfter)^[j] (.app .cb e.compile))) = _
    rw [denote_etaBefore_iterate, denote_etaAfter_iterate]
    change (etaBefore)^[i] ((etaAfter)^[j]
      (app (Algebra.denote .cb) (Algebra.denote e.compile))) = _
    rw [ih]
    rfl

theorem etaError_definable_clash (e : EtaError) :
    ∃ t : Term, (Algebra.denote t : Behavior) = etaError e ∧ GeneratedClash (Algebra.denote t) :=
  ⟨e.compile, denote_etaError e, by rw [denote_etaError]; exact etaError_generatedClash e⟩

end Observation.Behavior
end Hstar
