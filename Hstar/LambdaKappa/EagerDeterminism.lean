module

public import Hstar.LambdaKappa.EagerConstructors

/-!
# Determinism and a termination boundary for eager construction
-/

@[expose] public section

namespace Hstar.LambdaKappa

/-- Any two completed eager builds of a scoped term agree syntactically. -/
theorem EagerBuild.deterministic {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {t u v : LambdaKappa n} (hu : EagerBuild copy t u)
    (hv : EagerBuild copy t v) : u = v := by
  induction hu with
  | var | top | bot => cases hv; rfl
  | kon _ ih => cases hv with | kon h => rw [ih h]
  | lam _ ih => cases hv with | lam h => rw [ih h]
  | join _ _ ih₁ ih₂ => cases hv with | join h₁ h₂ => rw [ih₁ h₁, ih₂ h₂]
  | appKeep _ _ he ihf iha =>
    cases hv with
    | appKeep hf ha _ => rw [ihf hf, iha ha]
    | appStep hf ha he' _ =>
      obtain rfl := ihf hf
      obtain rfl := iha ha
      rw [he] at he'
      cases he'
  | appStep _ _ he _ ihf iha ih =>
    cases hv with
    | appKeep hf ha he' =>
      rw [← ihf hf, ← iha ha, he] at he'
      cases he'
    | appStep hf ha he' hr =>
      obtain rfl := ihf hf
      obtain rfl := iha ha
      rw [he] at he'
      cases he'
      exact ih hr

/-- The self-application function on a scope of size `n`. -/
def delta {n : Nat} : LambdaKappa n := .lam (.app (.var 0) (.var 0))

theorem not_isAffine_delta {n : Nat} : ¬ IsAffine (delta : LambdaKappa n) := by
  intro h
  exact (by decide : ¬ 2 ≤ 1) (IsAffine.varCount_le_one (t := .app (.var 0) (.var 0)) h 0)

theorem EagerBuild.delta (copy : {n : Nat} → LambdaKappa n → Bool) (n : Nat) :
    EagerBuild copy (LambdaKappa.delta : LambdaKappa n) LambdaKappa.delta := by
  have h : eagerLam (.app (.var 0) (.var 0) : LambdaKappa (n + 1)) = LambdaKappa.delta := by
    rw [eagerLam.eq_def]
    simp [varCount, LambdaKappa.delta]
  conv_rhs => rw [← h]
  exact .lam (.appKeep (copy := copy) (.var 0) (.var 0) rfl)

private theorem delta_self_root {copy : {n : Nat} → LambdaKappa n → Bool} {n : Nat}
    (hc : copy (delta : LambdaKappa n) = true) :
    eagerAppRoot copy (delta : LambdaKappa n) delta =
      some ⟨.app delta delta, .beta (.inr hc)⟩ := by
  have hc' : copy (.lam (.app (.var 0) (.var 0)) : LambdaKappa n) = true := hc
  simp [eagerAppRoot, delta, hc', substZero, subst]

private theorem EagerBuild.ne_delta_self {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {t u : LambdaKappa n} (h : EagerBuild copy t u) :
    copy (LambdaKappa.delta : LambdaKappa n) = true → t ≠ .app LambdaKappa.delta LambdaKappa.delta := by
  induction h with
  | var | bot | top | kon | lam | join => intro _ h; cases h
  | appKeep hf ha he =>
    intro hc h
    cases h
    rw [hf.deterministic (.delta copy _), ha.deterministic (.delta copy _), delta_self_root hc] at he
    cases he
  | appStep hf ha he _ _ _ ih =>
    intro hc h
    cases h
    obtain rfl := hf.deterministic (.delta copy _)
    obtain rfl := ha.deterministic (.delta copy _)
    rw [delta_self_root hc] at he
    cases he
    exact ih hc rfl

/-- If the selector can copy the duplicator, building its self-application
would require a strictly smaller derivation of the same build. -/
theorem not_eagerBuild_delta_self {copy : {n : Nat} → LambdaKappa n → Bool} {n : Nat}
    (hc : copy (delta : LambdaKappa n) = true) (u : LambdaKappa n) :
    ¬ EagerBuild copy (.app delta delta) u :=
  fun h => h.ne_delta_self hc rfl

end Hstar.LambdaKappa
