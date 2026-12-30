module

public import Hstar.Oracle.AuditFresh
public import Hstar.Oracle.LocalEquations
import Hstar.Oracle.AuditPrograms

/-! # An exact conversion criterion for guarded arithmetic

The data decoder is used only at the seed. The global decoder of the two
case tags is identity. The argument makes no assumption on the successor.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
open Reflection.Finite (Alphabet)
open LocalData (Equation tags resume)
variable {D : Type*} [CombinatoryAlgebra D] {a : Alphabet}
local notation "v(" t ")" => (Algebra.denote t : D)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

/-- The callback takes the recursive result at its argument and passes
it to the step function along with the original parameter. -/
theorem resume_at (h : Base D) (u b x : Term) (t : D) :
    v(resume u b x) ⬝ t = v(.b) ⬝ (v(.c) ⬝ v(b) ⬝ (v(x) ⬝ t)) ⬝
      (v(u) ⬝ (v(x) ⬝ t)) := by
  apply h.ext
  intro y
  simp only [resume,compose,act,unc_at,binary,fst_at,snd_at,Algebra.b_apply,Algebra.c_apply]

theorem seed_constant (h : Base D) (dec z : Term) :
    v(dec ◆ (Term.k ▹ z)) = v(Term.k ▹ (dec ▹ z)) := by
  apply h.ext
  intro t
  rw [compose,act,act,Algebra.k_apply,Algebra.k_apply,act]

theorem apply_constant (h : Base D) (f x : Term) :
    v(Formal.pointwise (Term.k ▹ f) x) = v(f ◆ x) := by
  apply h.ext
  intro t
  rw [shared,act,Algebra.k_apply,compose]

theorem right_branch (h : Base D) (x u w : Term) :
    v(Formal.pointwise (Formal.pointwise (Term.inr ◆ x) u) w) = v(Formal.pointwise w x) := by
  apply h.ext
  intro t
  rw [shared,shared,compose,inj,shared]

theorem unfold_fold (h : Base D) (a : Alphabet) (f b x y : Term) :
    v(Finite.bin (a.fold ▹ f ▹ b) x y) = v(Formal.pointwise
      (Formal.pointwise (a.k ◆ y) (f ◆ x)) (resume (a.fold ▹ f ▹ b) b x)) := by
  apply h.ext
  intro t
  rw [binary,act,act,fold_at,shared,shared,compose,compose,resume_at h,act,act]

theorem local_equations (h : Base D) (seed : v(a.k) ⬝ v(a.z) = v(.k))
    (extra : ∀ {x y}, a.extra x y → v(x) = v(y)) {x y : Term}
    (d : Equation a x y) : v(x) = v(y) := by
  cases d with
  | extra e => exact extra e
  | seed => rw [seed_constant h,act,act,seed,act]
  | applyConst => exact apply_constant h _ _
  | branch => exact right_branch h _ _ _
  | unfoldFold => exact unfold_fold h _ _ _ _ _

theorem tag_equations (h : Base D) (top : ∀ t : D, v(.top) ⬝ t = v(.top))
    (seed : v(a.k) ⬝ v(a.z) = v(.k)) (extra : ∀ {x y}, a.extra x y → v(x) = v(y))
    {x y : Term} (d : Finite.Converts (tags a) x y) : v(x) = v(y) :=
  equations ⟨h,top,Algebra.identity_apply _,fun _ => Algebra.identity_apply _,
    fun e => local_equations h seed extra e⟩ d

/-- Equality of closed programs by finite derivations allowing fresh probes. -/
def Closed (x y : Term) := Equal (.const x) (.const y)

theorem closed_iff (x y : Term) :
    Closed x y ↔ (Algebra.denote x : Open) = Algebra.denote y := by
  rw [repr_term,repr_term,cls_eq]
  rfl

/-- Eliminating all conversions is equivalent to computing the closed
seed and justifying the chosen background equations. -/
theorem tags_iff (a : Alphabet) :
    (∀ {x y}, Finite.Converts (tags a) x y → Closed x y) ↔
      Closed (a.k ▹ a.z) .k ∧ (∀ {x y}, a.extra x y → Closed x y) := by
  constructor
  · intro h
    refine ⟨(closed_iff ..).mpr ?_,fun e => h (.extra (.extra e))⟩
    have eq := (closed_iff ..).mp (h (.extra (Equation.seed (a := a))))
    have m := congrArg (fun f : Open => f ⬝ Algebra.denote .k) eq
    rwa [compose,act,act,Algebra.k_apply,Algebra.k_apply] at m
  rintro ⟨seed,extra⟩ x y d
  exact (closed_iff ..).mpr (tag_equations open_base open_top ((closed_iff ..).mp seed)
    (fun e => (closed_iff ..).mp (extra e)) d)

/-- Replace the background equations by exactly the closed audit derivations. -/
def withAudit (a : Alphabet) : Alphabet := { a with extra := Closed }

theorem tags_exact (seed : Closed (a.k ▹ a.z) .k) (x y : Term) :
    Finite.Converts (tags (withAudit a)) x y ↔ Closed x y :=
  ⟨(tags_iff (withAudit a)).mpr ⟨seed,fun e => e⟩,fun e => .extra (.extra e)⟩

/-- Soundness in the completion is a separate check. It uses the orbit
laws of the original alphabet, even if there is no finite seed proof. -/
theorem withAudit_valid (h : a.OrbitValid) : (withAudit a).OrbitValid := by
  have b : Base Behavior := by
    refine ⟨fun e => Behavior.ext e,?_⟩
    intro z
    rw [Behavior.denote_bottom]
    exact Behavior.bot_apply _
  have t : ∀ z : Behavior, Algebra.denote .top ⬝ z = Algebra.denote .top := by
    intro z
    rw [Behavior.denote_top]
    exact Behavior.top_apply _
  refine ⟨h.toOrbitSplit,?_⟩
  intro f g d
  exact congrArg embed (Equal.sound b t d (fun _ => ⊥))

end Hstar.Observation.Completion.Reflection.Audit
