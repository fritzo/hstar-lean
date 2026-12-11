module

public import Hstar.LambdaKappa.EagerWidth

/-!
# Quadratic upper bound for atoms-only rebuilding

Affine copies cannot introduce joins. An application of a flagged constant
also cannot retain its argument's joins. Combining the resulting join
count bound with the maximum size of a join-free projection bounds the
expanded output tree.
-/

@[expose] public section

namespace Hstar.LambdaKappa

/-- Number of binary joins in the expanded tree. -/
def joinCount {n : Nat} : LambdaKappa n → Nat
  | .var _ | .bot | .top => 0
  | .kon b | .lam b => joinCount b
  | .app f a => joinCount f + joinCount a
  | .join l r => 1 + joinCount l + joinCount r

theorem joinCount_le_nodes {n : Nat} (t : LambdaKappa n) : joinCount t ≤ nodes t := by
  induction t with
  | var | bot | top => exact Nat.zero_le _
  | kon b ih | lam b ih =>
    change joinCount b ≤ 1 + nodes b
    omega
  | app f a ihf iha =>
    change joinCount f + joinCount a ≤ 1 + nodes f + nodes a
    omega
  | join l r ihl ihr =>
    change 1 + joinCount l + joinCount r ≤ 1 + nodes l + nodes r
    omega

theorem IsAffine.joinCount_eq_zero {n : Nat} {t : LambdaKappa n} (h : IsAffine t) :
    joinCount t = 0 := by
  induction t with
  | var | bot | top => rfl
  | kon b ih | lam b ih => exact ih h
  | app f a ihf iha => simp only [joinCount, ihf h.1, iha h.2.1, Nat.add_zero]
  | join => exact h.elim

private theorem joinCount_rename {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m) :
    joinCount (t.rename ρ) = joinCount t := by
  induction t generalizing m with
  | var | bot | top => rfl
  | kon b ih | lam b ih => simp only [rename, joinCount, ih]
  | app f a ihf iha | join f a ihf iha => simp only [rename, joinCount, ihf, iha]

private theorem joinCount_subst_single {n m : Nat} (t : LambdaKappa n) (v : Fin n)
    (σ : Fin n → LambdaKappa m) (k : Nat)
    (h : ∀ i, joinCount (σ i) = if v = i then k else 0) :
    joinCount (t.subst σ) = joinCount t + varCount v t * k := by
  induction t generalizing m with
  | var i => rw [subst, h]; by_cases he : v = i <;> simp [joinCount, varCount, he]
  | bot | top => simp [subst, joinCount, varCount]
  | app f a ihf iha | join f a ihf iha =>
    simp only [subst, joinCount, varCount, ihf v σ h, iha v σ h, Nat.add_mul]
    omega
  | kon b ih => exact ih v σ h
  | lam b ih =>
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftSub, joinCount, Fin.succ_ne_zero]
    · simpa [liftSub, joinCount_rename] using h j

theorem joinCount_substZero {n : Nat} (b : LambdaKappa (n + 1)) (a : LambdaKappa n) :
    joinCount (b.substZero a) = joinCount b + varCount 0 b * joinCount a := by
  apply joinCount_subst_single
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [joinCount, Ne.symm (Fin.succ_ne_zero j)]

private theorem joinCount_dropZero {n : Nat} (b : LambdaKappa (n + 1)) :
    joinCount b.dropZero = joinCount b := by
  simp [dropZero, joinCount_substZero, joinCount]

private theorem joinCount_joinConstants_le {n : Nat} (l r : LambdaKappa n) :
    joinCount (joinConstants l r) ≤ 1 + joinCount l + joinCount r := by
  cases l <;> cases r <;> simp only [joinConstants, joinCount] <;> omega

private theorem joinCount_eagerKon_le {n : Nat} (t : LambdaKappa n) :
    joinCount (eagerKon t) ≤ joinCount t := by
  induction t with
  | var | app | lam | kon | bot | top => exact Nat.le_refl _
  | join l r ihl ihr =>
    rw [eagerKon, joinCount]
    have h := joinCount_joinConstants_le (eagerKon l) (eagerKon r)
    omega

private theorem joinCount_eagerLam_le {n : Nat} (t : LambdaKappa (n + 1)) :
    joinCount (eagerLam t) ≤ joinCount t := by
  rw [eagerLam.eq_def]
  by_cases h : varCount 0 t = 0
  · rw [ite_eq_left h, ← joinCount_dropZero t]
    exact joinCount_eagerKon_le t.dropZero
  · rw [ite_eq_right h]
    cases t with
    | join l r =>
      change joinCount (joinConstants (eagerLam l) (eagerLam r)) ≤ 1 + joinCount l + joinCount r
      have h₁ := joinCount_eagerLam_le l
      have h₂ := joinCount_eagerLam_le r
      have h₃ := joinCount_joinConstants_le (eagerLam l) (eagerLam r)
      omega
    | app f a =>
      cases a with
      | var v =>
        change joinCount (if v = 0 ∧ varCount 0 f = 0 then dropZero f else
          .lam (.app f (.var v))) ≤ _
        split
        · simp [joinCount_dropZero, joinCount]
        · exact Nat.le_refl _
      | bot | top | app | join | lam | kon => exact Nat.le_refl _
    | var | bot | top | lam | kon => exact Nat.le_refl _

private theorem isConst_joinConstants {n : Nat} (l r : LambdaKappa n)
    (hl : isConst l = true) (hr : isConst r = true) : isConst (joinConstants l r) = true := by
  cases l <;> cases r <;> simp_all [joinConstants, isConst]

private theorem isConst_eagerKon {n : Nat} (t : LambdaKappa n) : isConst (eagerKon t) = true := by
  induction t with
  | join l r ihl ihr => exact isConst_joinConstants _ _ ihl ihr
  | var | bot | top | app | lam | kon => rfl

theorem EagerBuild.preservesConst {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {t u : LambdaKappa n} (h : EagerBuild copy t u) (ht : isConst t = true) :
    isConst u = true := by
  induction h with
  | var | lam | appKeep | appStep => cases ht
  | bot | top => rfl
  | kon => exact isConst_eagerKon _
  | join _ _ ihl ihr =>
    have hh := Bool.and_eq_true_iff.mp ht
    exact isConst_joinConstants _ _ (ihl hh.1) (ihr hh.2)

private theorem eagerAppRoot_ne_none_of_const {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} (f a : LambdaKappa n) (h : isConst f = true) : eagerAppRoot copy f a ≠ none := by
  cases f with
  | var | lam | app => cases h
  | bot | top | kon => simp [eagerAppRoot]
  | join l r =>
    have hl := (Bool.and_eq_true_iff.mp h).1
    simp [eagerAppRoot, hl]

/-- Charge no joins to an argument whose head carries the constant flag.
Use the same convention inside joins, including after distribution. -/
private def joinBudget {n : Nat} : LambdaKappa n → Nat
  | .var _ | .bot | .top => 0
  | .kon b | .lam b => joinBudget b
  | .app f a => joinBudget f + if isConst f then 0 else joinBudget a
  | .join l r => 1 + joinBudget l + joinBudget r

private theorem joinBudget_le_joinCount {n : Nat} (t : LambdaKappa n) :
    joinBudget t ≤ joinCount t := by
  induction t with
  | var | bot | top => exact Nat.le_refl _
  | kon b ih | lam b ih => exact ih
  | app f a ihf iha => simp only [joinBudget, joinCount]; split <;> omega
  | join l r ihl ihr => simp only [joinBudget, joinCount]; omega

private theorem joinBudget_root_le {copy : {n : Nat} → LambdaKappa n → Bool}
    (hc : ∀ {n} (t : LambdaKappa n), copy t = true → IsAffine t)
    {n : Nat} {f a out : LambdaKappa n}
    (h : EagerStep (fun t => copy t = true) (.app f a) out) :
    joinBudget out ≤ joinCount f + if isConst f then 0 else joinCount a := by
  have hb := joinBudget_le_joinCount out
  cases h with
  | appBot | appTop | appKon => exact hb
  | @beta b a h =>
    rw [joinCount_substZero] at hb
    simp only [joinCount, isConst, Bool.false_eq_true, ite_false]
    rcases h with h | h
    · have hm := Nat.mul_le_mul_right (joinCount a) h
      rw [Nat.one_mul] at hm
      omega
    · rw [(hc a h).joinCount_eq_zero] at *
      omega
  | betaKon => simp only [joinCount, isConst, Bool.false_eq_true, ite_false] at *; exact hb
  | betaLeft | betaRight =>
    simp only [joinCount, joinCount_dropZero, isConst, Bool.false_eq_true, ite_false] at *
    omega
  | @appJoin l r a h =>
    have hl := joinBudget_le_joinCount l
    have hr := joinBudget_le_joinCount r
    have ha := joinBudget_le_joinCount a
    simp only [joinBudget, joinCount, isConst]
    rcases h with h | hlc | hrc
    · have hz := (hc a h).joinCount_eq_zero
      have hza : joinBudget a = 0 := by omega
      simp only [hza, hz, ite_self, Nat.add_zero]
      omega
    · by_cases he : isConst r = true <;> simp [hlc, he] <;> omega
    · by_cases he : isConst l = true <;> simp [hrc, he] <;> omega

/-- During a completed rebuild, affine copying and discard by constant
branches never increase the number of joins. -/
theorem EagerBuild.joinCount_le {copy : {n : Nat} → LambdaKappa n → Bool}
    (hc : ∀ {n} (t : LambdaKappa n), copy t = true → IsAffine t)
    {n : Nat} {t u : LambdaKappa n} (h : EagerBuild copy t u) :
    joinCount u ≤ joinCount t := by
  suffices joinCount u ≤ joinBudget t from Nat.le_trans this (joinBudget_le_joinCount t)
  induction h with
  | var | bot | top => exact Nat.le_refl _
  | @kon _ _ b _ ih => exact Nat.le_trans (joinCount_eagerKon_le b) ih
  | @lam _ _ b _ ih => exact Nat.le_trans (joinCount_eagerLam_le b) ih
  | @join _ _ _ x y _ _ ihx ihy =>
    have hxy := joinCount_joinConstants_le x y
    simp only [joinBudget]
    omega
  | @appKeep _ f a g b hf ha h ihf iha =>
    have hn : isConst f ≠ true := fun he =>
      eagerAppRoot_ne_none_of_const g b (hf.preservesConst he) h
    simp only [joinCount, joinBudget, ite_eq_right hn]
    omega
  | @appStep _ f a g b _ r hf ha _ _ ihf iha ihr =>
    have hr := joinBudget_root_le hc r.property
    simp only [joinBudget]
    by_cases h : isConst f = true
    · rw [ite_eq_left (hf.preservesConst h)] at hr
      rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      split at hr <;> omega

theorem nodes_le_joinCount_mul_projectionSize {n : Nat} (t : LambdaKappa n) :
    nodes t ≤ (joinCount t + 1) * projectionSize t + joinCount t := by
  induction t with
  | var | bot | top => exact Nat.le_refl _
  | kon b ih | lam b ih =>
    change 1 + nodes b ≤ (joinCount b + 1) * (1 + projectionSize b) + joinCount b
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | app f a ihf iha =>
    change 1 + nodes f + nodes a ≤
      (joinCount f + joinCount a + 1) * (1 + projectionSize f + projectionSize a) +
        (joinCount f + joinCount a)
    have hf := Nat.mul_le_mul_left (joinCount f)
      (show projectionSize f ≤ 1 + projectionSize f + projectionSize a by omega)
    have ha := Nat.mul_le_mul_left (joinCount a)
      (show projectionSize a ≤ 1 + projectionSize f + projectionSize a by omega)
    simp only [Nat.add_mul, Nat.one_mul] at *
    omega
  | join l r ihl ihr =>
    change 1 + nodes l + nodes r ≤
      (1 + joinCount l + joinCount r + 1) * max (projectionSize l) (projectionSize r) +
        (1 + joinCount l + joinCount r)
    have hl := Nat.mul_le_mul_left (joinCount l + 1)
      (Nat.le_max_left (projectionSize l) (projectionSize r))
    have hr := Nat.mul_le_mul_left (joinCount r + 1)
      (Nat.le_max_right (projectionSize l) (projectionSize r))
    simp only [Nat.add_mul, Nat.one_mul] at *
    omega

/-- Every completed atoms-only eager rebuild has at most quadratic expanded
size. The join-growth family meets this order. -/
theorem EagerBuild.nodes_le_atoms {n : Nat} {t u : LambdaKappa n}
    (h : EagerBuild atomsOnly t u) :
    nodes u ≤ (joinCount t + 1) * projectionSize t + joinCount t := by
  have hj := h.joinCount_le (by
    intro n x hx
    cases x with
    | var | bot | top => trivial
    | app | join | lam | kon => cases hx)
  have hw := h.projectionSize_le (by
    intro n x hx
    cases x with
    | var | bot | top => exact Nat.le_refl _
    | app | join | lam | kon => cases hx)
  exact Nat.le_trans (nodes_le_joinCount_mul_projectionSize u)
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hj 1) hw) hj)

theorem EagerBuild.nodes_le_atoms_square {n : Nat} {t u : LambdaKappa n}
    (h : EagerBuild atomsOnly t u) : nodes u ≤ (nodes t + 1) ^ 2 := by
  have hj := joinCount_le_nodes t
  have hw := projectionSize_le_nodes t
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hj 1) hw
  rw [Nat.pow_two, Nat.mul_add, Nat.mul_one]
  have hb := h.nodes_le_atoms
  omega

end Hstar.LambdaKappa
