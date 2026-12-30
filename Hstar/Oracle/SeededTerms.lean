module

public import Hstar.Oracle.SeededLogic
public import Hstar.Oracle.SeededCoverage
public import Hstar.Oracle.FeedbackScope
import Hstar.Oracle.OrbitData
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelPower

/-! # Finite programs for closure and coverage

The normalizer uses the same pointwise projection as the restriction rule.
The three equations involving this normalizer express stability under
precomposition, evaluation at the seed and coverage.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded
open DataTerms Generation Samples Sequent LocalData
open Reflection.Finite (Alphabet)
open Formal (pointwise first second)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div

def plus (a : Alphabet) (x y : Syntax a) := (basis (Syntax a)).bin (term a .j) x y

def normal (a : Alphabet) := Feedback.sectionTerm a ◆ (Term.b ▹ Term.div)
def precompose (u : Term) := Finite.unc ▹ pointwise second (u ◆ first)
def step (a : Alphabet) := normal a ◆ precompose a.s
def root (a : Alphabet) := pointwise .identity (Term.k ▹ a.z)
def scan (a : Alphabet) := root a ◆ pointwise (Term.closure ◆ (Term.k ▹ step a)) (normal a)
def observe (a : Alphabet) := a.choose ◆ a.fixedTerm
def probe (a : Alphabet) (x : Term) := pointwise (observe a ◆ first) (x ◆ second)
def upper (a : Alphabet) := Term.k ◆ Term.div ◆ scan a

inductive Equation (a : Alphabet) : Term → Term → Prop where
  | strict : Equation a (Term.div ◆ (Term.k ▹ Term.bottom)) (Term.k ▹ Term.bottom)
  | absorb : Equation a (step a ◆ normal a) (step a)
  | seed : Equation a (root a ◆ normal a) (Term.div ◆ root a)
  | least : Equation a (Finite.bin .j .identity (Term.k ▹ Term.bottom)) .identity
  | applyBox : Equation a (pointwise (Feedback.boxTerm ◆ first) second) (pointwise second first)
  | cover : Equation a (Finite.bin .j (probe a .identity) (probe a (upper a))) (probe a (upper a))

variable {a : Alphabet} (h : a.OrbitValid)
local notation "Z" => value a.z
local notation "S" => value a.s

theorem normal_eq (a : Alphabet) :
    value (normal a) = normalize (value (Feedback.sectionTerm a)) := by
  rw [normal, value_comp, value_app, Merge.value_div]
  rfl

theorem value_join (x y : Term) :
    value (Finite.bin .j x y) = value x ⊔ value y := by
  apply ext_app
  intro e
  rw [Finite.bin, Merge.point_at, value_comp, comp_apply,
    show value .j = embed (Algebra.denote Term.j) from rfl, j_apply, sup_app]

theorem shift_eq (u : Term) : value (precompose u) = Orbit.shift (value u) := by
  apply ext_app
  intro p
  apply ext_app
  intro x
  rw [precompose, value_app, Finite.unc_at, Merge.point_at, Merge.value_second,
    value_comp, comp_apply, Merge.value_first, Shallow.Basis.hd_pair,
    Shallow.Basis.tl_pair, Orbit.shift_at]

theorem step_eq (a : Alphabet) :
    value (step a) = comp (value (normal a)) (Orbit.shift (value a.s)) := by
  rw [step, value_comp, shift_eq]

theorem root_eq (a : Alphabet) : value (root a) = app box (value a.z) := by
  apply ext_app
  intro p
  rw [root, Merge.point_at, box_at, value_app, show value .k = K from rfl,
    k_apply, show value .identity = embed (Algebra.denote Term.identity) from rfl,
    identity_apply]

theorem scan_eq (a : Alphabet) :
    value (scan a) = Normalizes.scan (value (normal a)) (Orbit.shift (value a.s)) (value a.z) := by
  apply ext_app
  intro p
  rw [scan, value_comp, comp_apply, root_eq, box_at, Merge.point_at, value_comp, comp_apply,
    value_app, show value .k = K from rfl, k_apply, step_eq, Normalizes.scan_at]
  rfl

theorem probe_at (a : Alphabet) (x : Term) (e : Completion) :
    app (value (probe a x)) e =
      app (app (value (Feedback.sectionTerm a)) (app (value x) (app (value second) e)))
        (app (value first) e) := by
  simp only [probe, observe, Merge.point_at, value_comp, comp_apply, Finite.value_choose,
    tran_apply, Feedback.section_value, restrict_at, diagonal, Orbit.shift_at]

theorem probe_le (a : Alphabet) (x y : Term) :
    value (probe a x) ≤ value (probe a y) ↔
    comp (value (Feedback.sectionTerm a)) (value x) ≤
      comp (value (Feedback.sectionTerm a)) (value y) := by
  constructor
  · intro u
    refine le_of_app_le fun p => le_of_app_le fun q => ?_
    have k := app_mono u (le_refl (pair q p))
    rw [probe_at, probe_at, Merge.value_first, Merge.value_second,
      Shallow.Basis.hd_pair, Shallow.Basis.tl_pair] at k
    rwa [comp_apply, comp_apply]
  intro u
  apply le_of_app_le
  intro e
  rw [probe_at, probe_at]
  have k := app_mono u (le_refl (app (value second) e))
  rw [comp_apply, comp_apply] at k
  exact app_mono k le_rfl

include h

theorem domain_iff (x : Completion) :
    Domain (value (Feedback.sectionTerm a)) x ↔ ∃ i, Generation.run Z S i = x := by
  rw [Feedback.section_value, diagonal_domain, restrict_at, Finite.value_fixed]
  exact h.toOrbitSplit.recognizes x

theorem normalizes : Normalizes (Generation.run Z S) (value (normal a)) := by
  rw [normal_eq]
  exact (Feedback.Scope.sound h .generated).normalizes (domain_iff h)

theorem coverage_iff :
    value (probe a .identity) ≤ value (probe a (upper a)) ↔
      Normalizes.Covers (value (normal a)) (Orbit.shift S) Z := by
  rw [probe_le, upper, value_comp, value_comp, scan_eq, Merge.value_div,
    show value .identity = embed (Algebra.denote Term.identity) from rfl,
    show comp (value (Feedback.sectionTerm a)) (embed (Algebra.denote Term.identity)) =
      value (Feedback.sectionTerm a) from Shallow.Basis.concrete.right _]
  exact ((normalizes h).covers_iff_restrict
    (Feedback.Scope.sound h .generated) (domain_iff h) _ _).symm

/-- The final ground equation retains the strength of zero-set induction. -/
theorem cover_iff_inducts :
    value (Finite.bin .j (probe a .identity) (probe a (upper a))) = value (probe a (upper a)) ↔
      Normalizes.Inducts (Generation.run Z S) (Orbit.shift S) Z := by
  rw [value_join, sup_eq_right, coverage_iff h]
  exact (normalizes h).covers_iff_inducts 0 ((normalizes h).absorb_shift Nat.succ (fun _ => rfl))

theorem Equation.sound {x y : Term} (u : Equation a x y) : value x = value y := by
  cases u with
  | strict =>
    apply ext_app
    intro p
    rw [value_comp, comp_apply, value_app, show value .k = K from rfl,
      k_apply, Merge.value_div, value_bot, Kernel.normalize_zero]
  | absorb =>
    rw [value_comp, step_eq]
    exact (normalizes h).absorb_shift Nat.succ (fun _ => rfl)
  | seed =>
    apply ext_app
    intro p
    rw [value_comp, value_comp, comp_apply, comp_apply, root_eq, box_at, box_at,
      normal_eq, Merge.value_div]
    exact normalize_at ((domain_iff h Z).mpr ⟨0,rfl⟩) p
  | least =>
    apply ext_app
    intro e
    rw [value_join, sup_app, value_app, value_bot, show value .k = K from rfl,
      k_apply, sup_eq_left.mpr (embed_bot_le _)]
  | applyBox =>
    apply ext_app
    intro e
    rw [Merge.point_at, Merge.point_at, value_comp, comp_apply,
      show value Feedback.boxTerm = box from value_app .., box_at]
  | cover =>
    rw [value_join, sup_eq_right, coverage_iff h]
    exact (normalizes h).orbit_covers

omit h

def extend (a : Alphabet) : Alphabet :=
  { a with extra := fun x y => a.extra x y ∨ Feedback.Evaluation x y ∨ Equation a x y }

theorem valid (h : a.OrbitValid) : (extend a).OrbitValid where
  toOrbitSplit := h.toOrbitSplit
  sound := by
    rintro _ _ (e | e | e)
    · exact h.sound e
    · exact e.sound
    · exact e.sound h

def Supports (a : Alphabet) := ∀ {x y}, Equation a x y → term a x = term a y

theorem supports (a : Alphabet) (l : Feedback.Log) :
    Supports (l.extend (extend a)) := by
  intro x y e
  refine LocalData.convert (l.extend (extend a)) (.extra (.inl (.inr (.inr ?_))))
  cases e with
  | strict => exact .strict
  | absorb => exact .absorb
  | seed => exact .seed
  | least => exact .least
  | applyBox => exact .applyBox
  | cover => exact .cover

theorem evaluates (a : Alphabet) (l : Feedback.Log) : Feedback.Evaluates l (extend a) :=
  fun e => LocalData.convert _ (.extra (.inl (.inr (.inl e))))

theorem pointwise_plus (a : Alphabet) : Logic.Pointwise (plus a) :=
  fun _ _ _ => (basis (Syntax a)).bin_dot _ _ _ _

theorem coreLaws (a : Alphabet)
    (strict : term a (Term.div ◆ (Term.k ▹ Term.bottom)) = term a (Term.k ▹ Term.bottom))
    (least : term a (Finite.bin .j .identity (Term.k ▹ Term.bottom)) = term a .identity)
    (applyBox : term a (pointwise (Feedback.boxTerm ◆ first) second) =
      term a (pointwise second first))
    (cover : term a (Finite.bin .j (probe a .identity) (probe a (upper a))) =
      term a (probe a (upper a))) :
    Guarded.Induction.CoreLaws (term a (normal a)) (term a (precompose a.s))
      (term a .closure) (term a .div) (term a (observe a)) (plus a) where
  pointwise := pointwise_plus a
  constant := (machine a).applyConst
  shift := Guarded.Induction.shift (U := Syntax a)
  strict := strict
  least := Guarded.Induction.least (pointwise_plus a) least
  applyBox := Guarded.Induction.applyBox (U := Syntax a) applyBox
  cover := by
    have e := cover
    let b := Sequent.basis (Syntax a)
    let o := b.dot (term a (observe a)) b.hd
    let m := b.dot (term a .div) (term a (scan a))
    change plus a (b.sub o (b.dot b.i b.tl))
      (b.sub o (b.dot (b.dot b.k m) b.tl)) = b.sub o (b.dot (b.dot b.k m) b.tl) at e
    rw [b.left, b.assoc b.k] at e
    exact e
theorem laws (u : Supports a) :
    Guarded.Induction.Laws (term a (normal a)) (term a (precompose a.s))
      (term a .closure) (term a .div) (term a (observe a)) (plus a) where
  toCoreLaws := coreLaws a (u .strict) (u .least) (u .applyBox) (u .cover)
  absorb := u .absorb
  seed := u .seed

end Hstar.Observation.Completion.Reflection.Seeded
