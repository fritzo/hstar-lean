module

public import Hstar.Oracle.AuditLocalExact
public import Hstar.Oracle.FeedbackZero
import Hstar.Oracle.AuditPrograms

/-! # Two closed equations for the five feedback conversions

The first equation expresses compatibility with composition. The second
gives both the ordinary right unit and strictness. The evaluation
schemes already follow from the six closed laws.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
open Feedback (boxTerm Evaluation OrderLaw)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "J" => Term.j
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "v(" t ")" => (Algebra.denote t : Open)

def liftedJoin := Term.s ◆ (Term.b ▹ J)
def composeJoin := (Term.b ▹ Term.b) ◆ J
def joinComposites := Term.c ▹ (Term.b ◆ liftedJoin ◆ Term.b) ▹ Term.b
def divZero := Term.div ▹ BOT
def emptyTest := K ▹ divZero

/-- Only these two pairs are added to the six closed laws. -/
inductive JoinLaw : Term → Term → Prop where
  | distribute : JoinLaw composeJoin joinComposites
  | unit : JoinLaw (Term.c ▹ J ▹ emptyTest) .identity

/-- Extend the ground calculus by a relation on closed programs. -/
inductive Generated (r : Term → Term → Prop) : Term → Term → Prop where
  | base {x y} : Basis.Derives x y → Generated r x y
  | extra {x y} : r x y → Generated r x y
  | symm {x y} : Generated r x y → Generated r y x
  | trans {x y z} : Generated r x y → Generated r y z → Generated r x z
  | ap {f g x y} : Generated r f g → Generated r x y → Generated r (f ▹ x) (g ▹ y)

variable {x y : Term} {r : Term → Term → Prop}

theorem evaluation (e : Evaluation x y) : Basis.Derives x y := by
  apply (Basis.exact_iff ..).mpr
  apply (closed_iff ..).mpr
  cases e <;> apply open_base.ext <;> intro t <;>
    simp only [boxTerm,compose,act,Algebra.c_apply,Algebra.identity_apply]

theorem liftedJoin_at {D : Type*} [CombinatoryAlgebra D] (f g t : D) :
    Algebra.denote liftedJoin ⬝ f ⬝ g ⬝ t = Algebra.denote J ⬝ (f ⬝ t) ⬝ (g ⬝ t) := by
  rw [liftedJoin,compose,act,Algebra.s_apply,Algebra.b_apply]

theorem composeJoin_at {D : Type*} [CombinatoryAlgebra D] (f g u : D) :
    Algebra.denote composeJoin ⬝ f ⬝ g ⬝ u = Algebra.comp (Algebra.denote J ⬝ f ⬝ g) u := by
  rw [composeJoin,compose,act,Algebra.b_apply]
  rfl

theorem joinComposites_at {D : Type*} [CombinatoryAlgebra D] (f g u : D) :
    Algebra.denote joinComposites ⬝ f ⬝ g ⬝ u =
      Algebra.denote J ⬝ Algebra.comp f u ⬝ Algebra.comp g u := by
  rw [joinComposites,act,act,Algebra.c_apply,compose,Algebra.b_apply,compose,liftedJoin_at]
  rfl

theorem div_zero_fixed {D : Type*} [CombinatoryAlgebra D] :
    (Algebra.denote divZero : D) = Algebra.denote (Term.bottom.join (K ▹ divZero)) := by
  let f := (Algebra.denote .b : D) ⬝ (Algebra.denote J ⬝ Algebra.denote BOT) ⬝ Algebra.denote K
  have e : (Algebra.denote divZero : D) = Algebra.denote .leastFixedPoint ⬝ f :=
    Algebra.closed_abstract_apply_two _ _ _
  conv_lhs => rw [e,unfold_fixed,← e]
  unfold f
  rw [Algebra.b_apply]
  rfl

namespace Generated

theorem sound {D : Type*} [CombinatoryAlgebra D] (b : Base D)
    (top : ∀ z : D, Algebra.denote .top ⬝ z = Algebra.denote .top)
    (extra : ∀ {f g}, r f g → (Algebra.denote f : D) = Algebra.denote g)
    (d : Generated r x y) : (Algebra.denote x : D) = Algebra.denote y := by
  induction d with
  | base e => exact Equal.sound b top ((Basis.exact_iff ..).mp e) (fun _ => Algebra.denote .k)
  | extra e => exact extra e
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact congrArg₂ Algebra.app i j

theorem mono {s : Term → Term → Prop} (h : ∀ {f g}, r f g → s f g)
    (d : Generated r x y) : Generated s x y := by
  induction d with
  | base e => exact .base e
  | extra e => exact .extra (h e)
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact i.ap j

theorem refl (x : Term) : Generated r x x := .base (.refl x)

theorem of_open (e : v(x) = v(y)) : Generated r x y :=
  .base ((Basis.exact_iff ..).mpr ((closed_iff ..).mpr e))

theorem unit {u : Term} (e : Generated r (Term.c ▹ J ▹ u) .identity)
    (x : Term) : Generated r (x.join u) x := by
  refine .trans (y := Term.c ▹ J ▹ u ▹ x) (.of_open ?_) ?_
  · exact (Algebra.c_apply v(J) v(u) v(x)).symm
  exact (e.ap (.refl x)).trans (.of_open (Algebra.identity_apply v(x)))

/-- The right unit specializes exactly to the fixed point equation at
bottom. There is no appeal to leastness or distribution here. -/
theorem strict (e : Generated r (Term.c ▹ J ▹ emptyTest) .identity) :
    Generated r divZero BOT :=
  (Generated.of_open div_zero_fixed).trans (unit e BOT)

/-- Over any ground extension of the six laws, the single unit equation
is equivalent to the ordinary unit equation together with strictness. -/
theorem unit_iff :
    Generated r (Term.c ▹ J ▹ emptyTest) .identity ↔
    Generated r (Term.c ▹ J ▹ BOT) .identity ∧ Generated r (Term.div ◆ BOT) BOT := by
  have atBot : Generated r (Term.div ◆ BOT) emptyTest := by
    apply of_open
    apply open_base.ext
    intro t
    rw [compose,open_base.bot,emptyTest,act,Algebra.k_apply]
    rfl
  constructor
  · intro h
    have e : Generated r emptyTest BOT :=
      ((Generated.refl K).ap (strict h)).trans (.base (.symm (.given 5)))
    exact ⟨((Generated.refl (Term.c ▹ J)).ap e.symm).trans h,atBot.trans e⟩
  rintro ⟨u,s⟩
  exact ((Generated.refl (Term.c ▹ J)).ap (atBot.symm.trans s)).trans u

private theorem comp {f g : Term} (h : Generated r f g) (e : Generated r x y) :
    Generated r (f ◆ x) (g ◆ y) :=
  .ap (.ap (.refl _) h) e

/-- Pointwise distribution over application is a sufficient alternative
when this stronger equation is already available. -/
theorem distribute_of_pointwise (h : Generated r J liftedJoin) :
    Generated r composeJoin joinComposites := by
  have p := (Generated.refl Term.s).comp ((Generated.refl Term.b).ap h)
  have q := (Generated.refl Term.b).comp (p.comp (.refl Term.b))
  refine .trans ((Generated.refl (Term.b ▹ Term.b)).comp h) ?_
  refine .trans (.of_open ?_) (((Generated.refl Term.c).ap q).ap (.refl Term.b)).symm
  apply open_base.ext
  intro f
  apply open_base.ext
  intro g
  apply open_base.ext
  intro u
  apply open_base.ext
  intro t
  simp only [Term.comp,liftedJoin,act,Algebra.b_apply,Algebra.s_apply,Algebra.c_apply]

theorem order (e : OrderLaw x y) : Generated JoinLaw x y := by
  have h := unit_iff.mp (.extra JoinLaw.unit)
  cases e with
  | least => exact unit h.1 y
  | distribute f g u =>
    have m := (((Generated.extra JoinLaw.distribute).ap (.refl f)).ap (.refl g)).ap (.refl u)
    refine .trans (.of_open ?_) (m.trans (.of_open ?_))
    · exact (composeJoin_at v(f) v(g) v(u)).symm
    exact joinComposites_at v(f) v(g) v(u)
  | strict => exact h.2

end Generated

/-- Over an extensional algebra with bottom absorption, the two closed
laws are exactly the three order schemes quantified over the carrier. -/
theorem join_iff {D : Type*} [CombinatoryAlgebra D] (b : Base D) :
    let op := fun x y : D => Algebra.denote J ⬝ x ⬝ y
    let bot : D := Algebra.denote BOT
    (∀ {x y}, JoinLaw x y → (Algebra.denote x : D) = Algebra.denote y) ↔
      (∀ f g u, Algebra.comp (op f g) u = op (Algebra.comp f u) (Algebra.comp g u)) ∧
      (∀ x, op x bot = x) ∧ Algebra.comp (Algebra.denote .div) bot = bot := by
  intro op bot
  have atBot : Algebra.comp (Algebra.denote .div) bot = Algebra.denote emptyTest := by
    apply b.ext
    intro x
    rw [Algebra.comp_apply,b.bot,emptyTest,act,Algebra.k_apply]
    rfl
  rw [atBot]
  constructor
  · intro h
    have e (x : D) : op x (Algebra.denote emptyTest) = x := by
      have t := congrArg (fun f : D => f ⬝ x) (h .unit)
      rwa [act,act,Algebra.c_apply,Algebra.identity_apply] at t
    have d : (Algebra.denote divZero : D) = bot := div_zero_fixed.trans (e _)
    have z : (Algebra.denote emptyTest : D) = bot := by
      apply b.ext
      intro x
      rw [emptyTest,act,Algebra.k_apply,d,b.bot]
    refine ⟨?_,fun x => by rw [← z]; exact e _,z⟩
    intro f g u
    have t := congrArg (fun a : D => a ⬝ f ⬝ g ⬝ u) (h .distribute)
    rwa [composeJoin_at,joinComposites_at] at t
  rintro ⟨p,n,s⟩ _ _ d
  cases d with
  | distribute =>
    apply b.ext
    intro f
    apply b.ext
    intro g
    apply b.ext
    intro u
    rw [composeJoin_at,joinComposites_at]
    exact p f g u
  | unit =>
    apply b.ext
    intro x
    rw [act,act,Algebra.c_apply,Algebra.identity_apply,s]
    exact n x

end Hstar.Observation.Completion.Reflection.Audit
