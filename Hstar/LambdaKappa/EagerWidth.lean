module

public import Hstar.LambdaKappa.EagerConstructors

/-!
# Size of the largest join-free projection

A projection chooses one child of each join, independently at each node.
Its largest possible node count is additive through application, with a
maximum at a join. This size does not increase under atoms-only rebuilding.
-/

@[expose] public section

namespace Hstar.LambdaKappa

/-- Maximum node count of a tree obtained by choosing one child at every join. -/
def projectionSize {n : Nat} : LambdaKappa n → Nat
  | .var _ | .bot | .top => 1
  | .kon b | .lam b => 1 + projectionSize b
  | .app f a => 1 + projectionSize f + projectionSize a
  | .join l r => max (projectionSize l) (projectionSize r)

theorem projectionSize_le_nodes {n : Nat} (t : LambdaKappa n) :
    projectionSize t ≤ nodes t := by
  induction t with
  | var | top | bot => simp [projectionSize, nodes, complexity]
  | kon b ih | lam b ih =>
    change 1 + projectionSize b ≤ 1 + nodes b
    omega
  | app f a ihf iha =>
    change 1 + projectionSize f + projectionSize a ≤ 1 + nodes f + nodes a
    omega
  | join l r ihl ihr =>
    change max (projectionSize l) (projectionSize r) ≤ 1 + nodes l + nodes r
    omega

private theorem projectionSize_rename {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m) :
    projectionSize (t.rename ρ) = projectionSize t := by
  induction t generalizing m with
  | var | top | bot => rfl
  | kon b ih | lam b ih => simp only [rename, projectionSize, ih]
  | app f a ihf iha | join f a ihf iha => simp only [rename, projectionSize, ihf, iha]

private theorem projectionSize_subst_le {n m : Nat} (t : LambdaKappa n) (v : Fin n)
    (σ : Fin n → LambdaKappa m) (k : Nat)
    (h : ∀ i, projectionSize (σ i) ≤ 1 + if v = i then k else 0) :
    projectionSize (t.subst σ) ≤ projectionSize t + varCount v t * k := by
  induction t generalizing m with
  | var i =>
    simp only [subst, projectionSize, varCount]
    by_cases he : v = i <;> simpa [he] using h i
  | bot | top => simp [subst, projectionSize, varCount]
  | app f a ihf iha =>
    have hf := ihf v σ h
    have ha := iha v σ h
    simp only [subst, projectionSize, varCount, Nat.add_mul]
    omega
  | join l r ihl ihr =>
    have hl := ihl v σ h
    have hr := ihr v σ h
    simp only [subst, projectionSize, varCount, Nat.add_mul]
    omega
  | kon b ih =>
    have hb := ih v σ h
    simp only [subst, projectionSize, varCount]
    omega
  | lam b ih =>
    have hlift : ∀ i, projectionSize (liftSub σ i) ≤ 1 + if v.succ = i then k else 0 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [liftSub, projectionSize, Fin.succ_ne_zero]
      · simpa [liftSub, projectionSize_rename] using h j
    have hb := ih v.succ (liftSub σ) hlift
    simp only [subst, projectionSize, varCount]
    omega

theorem projectionSize_substZero_le {n : Nat} (b : LambdaKappa (n + 1)) (a : LambdaKappa n) :
    projectionSize (b.substZero a) ≤ projectionSize b + varCount 0 b * (projectionSize a - 1) := by
  apply projectionSize_subst_le
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change projectionSize a ≤ 1 + (if (0 : Fin (n + 1)) = 0 then projectionSize a - 1 else 0)
    rw [ite_eq_left rfl]
    omega
  · simp [projectionSize, Ne.symm (Fin.succ_ne_zero j)]

private theorem projectionSize_dropZero_le {n : Nat} (b : LambdaKappa (n + 1)) :
    projectionSize b.dropZero ≤ projectionSize b := by
  simpa [dropZero, projectionSize] using projectionSize_substZero_le b (.bot : LambdaKappa n)

private theorem projectionSize_joinConstants_le {n : Nat} (l r : LambdaKappa n) :
    projectionSize (joinConstants l r) ≤ max (projectionSize l) (projectionSize r) := by
  cases l <;> cases r <;> simp only [joinConstants, projectionSize] <;> omega

private theorem projectionSize_eagerKon_le {n : Nat} (t : LambdaKappa n) :
    projectionSize (eagerKon t) ≤ 1 + projectionSize t := by
  induction t with
  | var | app | lam | kon => exact Nat.le_refl _
  | bot | top => simp [projectionSize, eagerKon]
  | join l r ihl ihr =>
    rw [eagerKon, projectionSize]
    have h := projectionSize_joinConstants_le (eagerKon l) (eagerKon r)
    omega

private theorem projectionSize_eagerLam_le {n : Nat} (t : LambdaKappa (n + 1)) :
    projectionSize (eagerLam t) ≤ 1 + projectionSize t := by
  rw [eagerLam.eq_def]
  by_cases h : varCount 0 t = 0
  · rw [ite_eq_left h]
    have h₁ := projectionSize_eagerKon_le t.dropZero
    have h₂ := projectionSize_dropZero_le t
    omega
  · rw [ite_eq_right h]
    cases t with
    | join l r =>
      change projectionSize (joinConstants (eagerLam l) (eagerLam r)) ≤
        1 + max (projectionSize l) (projectionSize r)
      have h₁ := projectionSize_eagerLam_le l
      have h₂ := projectionSize_eagerLam_le r
      have h₃ := projectionSize_joinConstants_le (eagerLam l) (eagerLam r)
      omega
    | app f a =>
      cases a with
      | var v =>
        change projectionSize (if v = 0 ∧ varCount 0 f = 0 then dropZero f else
          .lam (.app f (.var v))) ≤ _
        split
        · have hf := projectionSize_dropZero_le f
          simp only [projectionSize]
          omega
        · exact Nat.le_refl _
      | bot | top | app | join | lam | kon => exact Nat.le_refl _
    | var | bot | top | lam | kon => exact Nat.le_refl _

private theorem projectionSize_appStep_le {copy : {n : Nat} → LambdaKappa n → Bool}
    (hc : ∀ {n} (t : LambdaKappa n), copy t = true → projectionSize t ≤ 1)
    {n : Nat} {f a r : LambdaKappa n} (h : EagerStep (fun t => copy t = true) (.app f a) r) :
    projectionSize r ≤ projectionSize (.app f a) := by
  cases h with
  | appBot | appTop | appKon =>
    simp only [projectionSize]
    omega
  | @beta b a h =>
    have hs := projectionSize_substZero_le b a
    rcases h with h | h
    · have hm := Nat.mul_le_mul_right (projectionSize a - 1) h
      simp only [projectionSize, Nat.one_mul] at *
      omega
    · have hz : projectionSize a - 1 = 0 := by have := hc a h; omega
      rw [hz, Nat.mul_zero, Nat.add_zero] at hs
      simp only [projectionSize]
      omega
  | betaKon | appJoin =>
    simp only [projectionSize]
    omega
  | @betaLeft f x a _ =>
    have hx := projectionSize_dropZero_le x
    simp only [projectionSize]
    omega
  | @betaRight f x a _ =>
    have hf := projectionSize_dropZero_le f
    simp only [projectionSize]
    omega

/-- The projection bound uses only the size-one condition at actual copy
decisions. In particular it holds for all atoms-only rebuilds. -/
theorem EagerBuild.projectionSize_le {copy : {n : Nat} → LambdaKappa n → Bool}
    (hc : ∀ {n} (t : LambdaKappa n), copy t = true → projectionSize t ≤ 1)
    {n : Nat} {t u : LambdaKappa n} (h : EagerBuild copy t u) :
    projectionSize u ≤ projectionSize t := by
  induction h with
  | var | bot | top => exact Nat.le_refl _
  | @kon _ _ b _ ih =>
    have hb := projectionSize_eagerKon_le b
    simp only [projectionSize]
    omega
  | @lam _ _ b _ ih =>
    have hb := projectionSize_eagerLam_le b
    simp only [projectionSize]
    omega
  | @join _ _ _ x y _ _ ihx ihy =>
    have hxy := projectionSize_joinConstants_le x y
    simp only [projectionSize]
    omega
  | appKeep _ _ _ ihf iha => simp only [projectionSize]; omega
  | @appStep _ _ _ g b _ r _ _ _ _ ihf iha ihr =>
    have hr := projectionSize_appStep_le hc r.property
    simp only [projectionSize] at *
    omega

end Hstar.LambdaKappa
