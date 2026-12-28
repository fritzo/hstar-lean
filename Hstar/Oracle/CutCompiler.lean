module

public import Hstar.Oracle.CutDerivation
public import Hstar.Oracle.PowerArithmetic

/-! # A proof translation from full second-order arithmetic to zero implications -/

@[expose] public section
namespace Hstar.Power
open Observation Completion Completion.Cut Base
variable {Γ : Ctx} {s : Base}

abbrev Guards (Γ : Ctx) := Γ.map numeric

theorem guard_index (v : Var Γ s) : (Guards Γ)[index v]? = some (numeric s) := by
  induction v with
  | here => rfl
  | there _ ih => exact ih

def lowerFits {s : Base} (a : Term Γ s) : Fits (Guards Γ) (numeric s) (lower a) :=
  match a with
  | .var v => .var _ _ (guard_index v)
  | .zero => .zero
  | .succ a => .succ (lowerFits a)
  | .add a b => .add (lowerFits a) (lowerFits b)
  | .mul a b => .mul (lowerFits a) (lowerFits b)
  | .name p => .collect (lower p)

theorem lower_extn (a : Term Γ sets) : lower (extn a) = ext (lower a) := by
  rw [extn, lower, lower_wk]
  rfl

theorem lower_induction (a : Term Γ sets) : lower (inductionLaw a) = progress (lower a) := by
  simp only [inductionLaw, lower, lower_wk, lower_extn]
  rfl

theorem lower_collect (p : Pred (num :: Γ)) :
    lower (comprehension p) = deny (Raw.all (deny (agrees (lower p)))) := by
  have e : lower (ren (upRen num (fun i => .there i) : Ren (num :: Γ) (num :: sets :: Γ)) p)
      = ins (lower p) := by
    rw [ins, Raw.ren_as_sub]
    apply lower_ren
    intro t i
    cases i <;> rfl
  simp only [comprehension, someOf, neg, describes, iffOf, lower, lower_extn, e]
  rfl

/-- Only raw syntax and the guard bits survive in the target sequent. -/
def lowerProof {Γ : Ctx} {p : Pred Γ} (d : Deriv .full p) : Seq (Guards Γ) .unit (lower p) := by
  match d with
  | .k _ _ => exact .implies (.curry (.left _ _))
  | .dist _ _ _ =>
    exact .implies (.curry (.curry (.applyImp
      (.applyImp (.trans (.left _ _) (.left _ _)) (.right _ _))
      (.applyImp (.trans (.left _ _) (.right _ _)) (.right _ _)))))
  | .dne _ => exact .implies (.classical _)
  | .pair _ _ => exact .implies (.curry (.refl _))
  | .left _ _ => exact .implies (.left _ _)
  | .right _ _ => exact .implies (.right _ _)
  | .mp i j => exact .applyImp (lowerProof i) (lowerProof j)
  | .instN p a =>
    rw [lower, lower, lower_at]
    exact .implies (.inst _ (lowerFits a))
  | .instS p i =>
    rw [lower, lower, lower_at]
    exact .implies (.inst _ (lowerFits (.var i)))
  | .distAll a b =>
    simp only [lower]
    exact .implies (.curry (.adj (.applyImp (.trans (.left _ _) (.counit _))
      (.trans (.right _ _) (.counit _)))))
  | .vac t p =>
    rw [lower, lower, lower_wk]
    exact .implies (.adj (.refl _))
  | .generalize i => exact .adj (lowerProof i)
  | .eqRefl _ => exact .eqRefl _
  | .replace a b p =>
    simp only [lower, lower_at]
    exact .implies (.curry (.replace _ _ _))
  | .disjoint a => exact .implies (.disjoint (lowerFits a))
  | .injective a b => exact .implies (.injective (lowerFits a) (lowerFits b))
  | .addZ a => exact .addZ (lowerFits a)
  | .addS a b => exact .addS (lowerFits a) (lowerFits b)
  | .mulZ a => exact .mulZ (lowerFits a)
  | .mulS a b => exact .mulS (lowerFits a) (lowerFits b)
  | .extra ax =>
    cases ax with
    | induct i => rw [lower_induction]; exact .induct _
    | collect p _ => rw [lower_collect]; exact .comprehend _

theorem lowerProof_zero {p : Pred []} (d : Deriv .full p) (ρ : Store) :
    Raw.run ρ (lower p) = embed (⊥ : Behavior) :=
  (lowerProof d).sound ρ (by intro i b h; simp [Guards] at h)
    ((Raw.imp_iff _ _ _).mpr id)

end Hstar.Power
