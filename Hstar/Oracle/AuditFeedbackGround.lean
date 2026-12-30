module

public import Hstar.Oracle.AuditFeedback
public import Hstar.Oracle.FeedbackReduction
public import Hstar.Oracle.LayerStrength
import Hstar.Oracle.AuditLocalShape
import Hstar.Oracle.FeedbackStrength
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.AuditLocalRelative

/-! # Arithmetic and feedback with eight closed equations

Replace the background equations with the six audit laws and the two
join laws. The seed computes on canonical trees. At every subsequent
stage, conversion requires only the ground calculus and the recorded
equations. All three imports can be removed.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
open Reflection.Finite (Alphabet)
open Feedback (Log exports EqualAt Provable)
open Generation.Layer (Shape)
open LocalData (tags target)
open DataTerms (value)
local infixl:70 " ▹ " => Term.app

private theorem behavior_base : Base Behavior := by
  refine ⟨fun e => Behavior.ext e,?_⟩
  intro t
  rw [Behavior.denote_bottom]
  exact Behavior.bot_apply _

theorem JoinLaw.sound {x y : Term} (d : JoinLaw x y) :
    (Algebra.denote x : Behavior) = Algebra.denote y := by
  refine (join_iff behavior_base).mpr ⟨?_,?_,?_⟩ d
  · intro f g u
    apply Behavior.ext
    intro t
    change Algebra.comp (f ⊔ g) u ⬝ t = Behavior.app (Algebra.comp f u ⊔ Algebra.comp g u) t
    rw [Algebra.comp_apply,Behavior.sup_app]
    exact (Behavior.sup_app f g (u ⬝ t)).trans
      (congrArg₂ (· ⊔ ·) (Algebra.comp_apply f u t) (Algebra.comp_apply g u t)).symm
  · intro x
    change x ⊔ Algebra.denote Term.bottom = x
    rw [Behavior.denote_bottom,sup_bot_eq]
  apply Behavior.ext
  intro t
  change Algebra.comp (Algebra.denote .div) (Algebra.denote .bottom) ⬝ t =
    (Algebra.denote .bottom : Behavior) ⬝ t
  rw [Algebra.comp_apply,behavior_base.bot,Behavior.denote_bottom]
  exact Behavior.div_bot

/-- Replace the background by the six laws and the chosen closed pairs. -/
def background (r : Term → Term → Prop) (a : Alphabet) : Alphabet :=
  { a with extra := Generated r }

variable {a : Alphabet} {l : Log} {x y : Term} {r : Term → Term → Prop}

theorem background_valid (h : a.OrbitValid) (s : ∀ {f g}, r f g → value f = value g) :
    (background r a).OrbitValid := by
  refine ⟨h.toOrbitSplit,?_⟩
  intro f g d
  change Generated r f g at d
  induction d with
  | base e => exact (withAudit_valid h).sound ((Basis.exact_iff ..).mp e)
  | extra e => exact s e
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => rw [DataTerms.value_app,DataTerms.value_app,i,j]

theorem ordered_valid (h : a.OrbitValid) : (background JoinLaw a).OrbitValid :=
  background_valid h fun e => congrArg embed (JoinLaw.sound e)

theorem imports (a : Alphabet) :
    let t := background JoinLaw a
    EqualAt t (Feedback.both t) = EqualAt t (exports (Feedback.both t)) ∧
    Provable t (Feedback.both t) = Provable t (exports (Feedback.both t)) :=
  Feedback.only_exports (a := background JoinLaw a)
    (fun e => LocalData.convert _ (.extra (.inl (.base (evaluation e)))))
    (fun e => LocalData.convert _ (.extra (.inl (Generated.order e))))

/-- Closed equations available after adding the entries of the given log. -/
def recorded (r : Term → Term → Prop) (l : Log) (x y : Term) :=
  r x y ∨ (x, y) ∈ l.equations

private theorem recorded_derive (d : Generated (recorded r l) x y) :
    l.Same (background r a) x y := by
  apply (Finite.code_eq ..).mpr
  induction d with
  | base e => exact .extra (LocalData.Equation.extra (.inl (.base e)))
  | extra e =>
    cases e with
    | inl m => exact .extra (LocalData.Equation.extra (.inl (.extra m)))
    | inr m => exact .extra (LocalData.Equation.extra (.inr m))
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact i.ap j

private theorem original (seed : Generated (recorded r l) (a.k ▹ a.z) .k)
    (d : Finite.Converts (tags (Basis.relative a)) x y) : Generated (recorded r l) x y := by
  have e := (Basis.relative_iff ..).mp d
  clear d
  induction e with
  | base b => exact .base b
  | seed => exact seed
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact i.ap j

theorem same_of_seed (seed : Generated (recorded r l) (a.k ▹ a.z) .k) (x y : Term) :
    l.Same (background r a) x y ↔ Generated (recorded r l) x y := by
  refine ⟨fun e => ?_,recorded_derive⟩
  have d := (Finite.code_eq ..).mp e
  clear e
  induction d with
  | @extra x y e =>
    change LocalData.Equation (l.extend (background r a)) x y at e
    cases e with
    | extra u =>
      cases u with
      | inl v => exact Generated.mono (fun e => Or.inl e) v
      | inr v => exact .extra (.inr v)
    | seed => exact original seed (.extra (LocalData.Equation.seed (a := Basis.relative a)))
    | applyConst => exact original seed (.extra (LocalData.Equation.applyConst (a := Basis.relative a) _ _))
    | branch => exact original seed (.extra (LocalData.Equation.branch (a := Basis.relative a) _ _ _))
    | unfoldFold => exact original seed (.extra (LocalData.Equation.unfoldFold (a := Basis.relative a) _ _ _ _))
  | base b => exact original seed (.base b)
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact i.ap j
  | under => exact original seed (.under _ _)
  | beta => exact original seed (.beta _)
  | tagSeed => exact original seed .tagSeed
  | tagNext => exact original seed .tagNext
  | cancel => exact original seed .cancel
  | previous => exact original seed .previous
  | seed => exact original seed (.seed _ _ _)
  | next => exact original seed (.next _ _ _ _)

/-- For arbitrary background equations, even those depending on the
data presentation, the exact ground conversion criterion is decoding
the seed in the current log. -/
theorem same_criterion (a : Alphabet) (r : Term → Term → Prop) (l : Log) :
    (∀ x y, l.Same (background r a) x y ↔ Generated (recorded r l) x y) ↔
      Generated (recorded r l) (a.k ▹ a.z) .k := by
  refine ⟨fun exactness => ?_,same_of_seed⟩
  have e := (exactness _ _).mp (LocalData.convert (l.extend (background r a)) .seed)
  refine .trans (.of_open ?_) ((e.ap (.refl .k)).trans (.of_open ?_))
  · rw [act,act,compose,act,Algebra.k_apply]
    rfl
  rw [act,act,Algebra.k_apply]

theorem same_iff (r : Term → Term → Prop) (seed : Closed (a.k ▹ a.z) .k) (l : Log) (x y : Term) :
    l.Same (background r a) x y ↔ Generated (recorded r l) x y :=
  same_of_seed (.base ((Basis.exact_iff ..).mpr seed)) x y

open Power (Ctx Pred Env)

/-- At every log the ground calculus is exact and translates all
reference proofs. Reachability is needed for truth of closed targets. -/
theorem trees_feedback (label : Term) :
    let t := background JoinLaw ((Shape.trees label).alphabet .identity .identity)
    let r := exports (Feedback.both t)
    (∀ l x y, Log.Same l t x y ↔ Generated (recorded JoinLaw l) x y) ∧
      (∀ l {Γ : Ctx} (p : Pred Γ), Power.Deriv .full p → Log.Has l t (target t p)) ∧
      (∀ l, Feedback.Reach t r l → ∀ (p : Pred []) (ρ : Env []),
        Log.Has l t (target t p) → Power.eval ρ p) := by
  have h := ordered_valid (Shape.trees_valid label)
  exact ⟨same_iff JoinLaw ((closed_iff ..).mpr
      (Algebra.reduces_sound (shape_seed_reduce (a := Shape.trees label) rfl))),
    fun l {_} _ d => l.compile _ d,
    fun _ d _ ρ => d.closed h (Feedback.safe_of h (fun v => False.elim v) id) ρ⟩

end Hstar.Observation.Completion.Reflection.Audit
