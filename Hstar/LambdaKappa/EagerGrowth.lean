module

public import Hstar.LambdaKappa.Eager
import Hstar.LambdaKappa.EagerSize

/-!
# Exponential growth under uncapped affine copying

A duplicator packages two copies of its argument as `λ k. k a a`. A
package of a closed affine term is again affine. A package of a free
variable has two occurrences of that variable and blocks the next copy
until the free variable is replaced by a closed affine seed.
-/

@[expose] public section

namespace Hstar.LambdaKappa

private theorem liftRen_injective {n m : Nat} {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) : Function.Injective (liftRen ρ) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro _; rfl
  · intro h
    exact (Fin.succ_ne_zero (ρ j) h.symm).elim
  · intro h
    exact (Fin.succ_ne_zero (ρ i) h).elim
  · intro h
    exact congrArg Fin.succ (hρ (Fin.succ_inj.mp h))

private theorem varCount_rename_image {n m : Nat} (t : LambdaKappa n) {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) (v : Fin n) :
    varCount (ρ v) (t.rename ρ) = varCount v t := by
  induction t generalizing m with
  | var i => simp [rename, varCount, hρ.eq_iff]
  | bot | top => rfl
  | app f a ihf iha => simp only [rename, varCount, ihf hρ v, iha hρ v]
  | join a b iha ihb => simp only [rename, varCount, iha hρ v, ihb hρ v]
  | kon b ih => exact ih hρ v
  | lam b ih => exact ih (liftRen_injective hρ) v.succ

private theorem varCount_rename_outside {n m : Nat} (t : LambdaKappa n)
    (ρ : Fin n → Fin m) (v : Fin m) (h : ∀ i, v ≠ ρ i) :
    varCount v (t.rename ρ) = 0 := by
  induction t generalizing m with
  | var i => simp [rename, varCount, h i]
  | bot | top => rfl
  | app f a ihf iha => simp [rename, varCount, ihf _ _ h, iha _ _ h]
  | join a b iha ihb => simp [rename, varCount, iha _ _ h, ihb _ _ h]
  | kon b ih => exact ih ρ v h
  | lam b ih =>
    apply ih
    intro i
    refine Fin.cases (Fin.succ_ne_zero v) (fun j hj => h j (Fin.succ_inj.mp hj)) i

theorem IsAffine.rename {n m : Nat} {t : LambdaKappa n} (h : IsAffine t)
    {ρ : Fin n → Fin m} (hρ : Function.Injective ρ) : IsAffine (t.rename ρ) := by
  induction t generalizing m with
  | var | bot | top => trivial
  | kon b ih => exact ih h hρ
  | lam b ih => exact ih h (liftRen_injective hρ)
  | join => exact h.elim
  | app f a ihf iha =>
    refine ⟨ihf h.1 hρ, iha h.2.1 hρ, ?_⟩
    intro v
    classical
    by_cases hv : ∃ i, v = ρ i
    · obtain ⟨i, rfl⟩ := hv
      rw [varCount_rename_image f hρ, varCount_rename_image a hρ]
      exact h.2.2 i
    · rw [varCount_rename_outside f ρ v (fun i hi => hv ⟨i, hi⟩),
        varCount_rename_outside a ρ v (fun i hi => hv ⟨i, hi⟩)]
      decide


theorem IsAffine.of_rename {n m : Nat} {t : LambdaKappa n} {ρ : Fin n → Fin m}
    (h : IsAffine (t.rename ρ)) (hρ : Function.Injective ρ) : IsAffine t := by
  induction t generalizing m with
  | var | bot | top => trivial
  | kon b ih => exact ih h hρ
  | lam b ih => exact ih h (liftRen_injective hρ)
  | join => exact h
  | app f a ihf iha =>
    refine ⟨ihf h.1 hρ, iha h.2.1 hρ, fun i => ?_⟩
    have hi := h.2.2 (ρ i)
    rw [varCount_rename_image f hρ, varCount_rename_image a hρ] at hi
    exact hi

theorem complexity_rename_mono (w : Weights) {n m : Nat} (t : LambdaKappa n)
    (ρ : Fin n → Fin m) (hρ : ∀ i, i.val ≤ (ρ i).val) :
    complexity w t ≤ complexity w (t.rename ρ) := by
  induction t generalizing m with
  | var i =>
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hρ i)) _
  | bot | top => exact Nat.le_refl _
  | app f a ihf iha | join f a ihf iha =>
    exact Nat.add_le_add (Nat.add_le_add_left (ihf ρ hρ) _) (iha ρ hρ)
  | kon b ih => exact Nat.add_le_add_left (ih ρ hρ) _
  | lam b ih =>
    apply Nat.add_le_add_left (ih (liftRen ρ) ?_)
    intro i
    refine Fin.cases (Nat.le_refl _) (fun j => ?_) i
    exact Nat.succ_le_succ (hρ j)

@[simp] theorem atomsOnly_rename {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m) :
    atomsOnly (t.rename ρ) = atomsOnly t := by
  cases t <;> rfl

/-- A capped policy may lose copy permission after shifting but cannot
gain it. -/
theorem cappedAffineCopy_shift_false (w : Weights) (cap : Nat) {n : Nat}
    (a : LambdaKappa n) (ha : cappedAffineCopy w cap a = false) :
    cappedAffineCopy w cap (a.rename Fin.succ) = false := by
  apply (Bool.eq_false_or_eq_true _).resolve_left
  intro he
  obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp he
  have hAffine := ((isAffine_eq_true _).mp hf).of_rename (fun _ _ h => Fin.succ_inj.mp h)
  have hm := complexity_rename_mono w a Fin.succ (fun i => Nat.le_succ i.val)
  have hb : complexity w (a.rename Fin.succ) ≤ cap := of_decide_eq_true hg
  have htrue : cappedAffineCopy w cap a = true :=
    Bool.and_eq_true_iff.mpr ⟨(isAffine_eq_true _).mpr hAffine,
      decide_eq_true (Nat.le_trans hm hb)⟩
  rw [ha] at htrue
  cases htrue

private theorem subst_rename {n m k : Nat} (t : LambdaKappa n)
    (ρ : Fin n → Fin m) (σ : Fin m → LambdaKappa k) :
    (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i)) := by
  induction t generalizing m k with
  | var | bot | top => rfl
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | join a b iha ihb => simp only [rename, subst, iha, ihb]
  | kon b ih => simp only [rename, subst, ih]
  | lam b ih =>
    simp only [rename, subst, ih]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem subst_variables {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m) :
    t.subst (fun i => .var (ρ i)) = t.rename ρ := by
  induction t generalizing m with
  | var | bot | top => rfl
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | join a b iha ihb => simp only [rename, subst, iha, ihb]
  | kon b ih => simp only [rename, subst, ih]
  | lam b ih =>
    simp only [rename, subst]
    rw [← ih]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Package two copies as a function of a fresh head variable. -/
def pairCopies {n : Nat} (a : LambdaKappa n) : LambdaKappa n :=
  .lam (.app (.app (.var 0) (a.rename Fin.succ)) (a.rename Fin.succ))

private theorem nodes_pairCopies {n : Nat} (a : LambdaKappa n) :
    nodes (pairCopies a) = 4 + 2 * nodes a := by
  change 1 + (1 + (1 + 1 + nodes (a.rename Fin.succ)) + nodes (a.rename Fin.succ)) = _
  rw [nodes_rename]
  omega

private theorem isAffine_pairCopies {a : LambdaKappa 0} (ha : IsAffine a) :
    IsAffine (pairCopies a) := by
  have hshift : IsAffine (a.rename Fin.succ) :=
    ha.rename (fun _ _ h => Fin.succ_inj.mp h)
  have hzero : ∀ i, varCount i (a.rename Fin.succ) = 0 :=
    fun i => varCount_rename_outside a Fin.succ i (fun j => Fin.elim0 j)
  refine ⟨⟨trivial, hshift, ?_⟩, hshift, ?_⟩
  all_goals
    intro i
    simp only [varCount, hzero, Nat.add_zero]
    split <;> decide

private def duplicator : LambdaKappa 0 := .lam (pairCopies (.var 0))

private def cascade (k : Nat) : LambdaKappa 1 :=
  match k with
  | 0 => pairCopies (.var 0)
  | k + 1 => .app (duplicator.rename Fin.elim0) (cascade k)

private def expanded (k : Nat) : LambdaKappa 0 :=
  match k with
  | 0 => pairCopies identity
  | k + 1 => pairCopies (expanded k)

private theorem expanded_isAffine (k : Nat) : IsAffine (expanded k) := by
  induction k with
  | zero => exact isAffine_pairCopies trivial
  | succ k ih => exact isAffine_pairCopies ih

private theorem cascade_not_affine (k : Nat) : ¬ IsAffine (cascade k) := by
  induction k with
  | zero =>
    intro h
    have hv := h.varCount_le_one 0
    exact (by decide : ¬ 2 ≤ 1) hv
  | succ k ih => exact fun h => ih h.2.1

private theorem subst_cascade_succ (k : Nat) :
    (cascade (k + 1)).substZero identity = .app duplicator ((cascade k).substZero identity) := by
  change LambdaKappa.app ((duplicator.rename Fin.elim0).subst (Fin.cases identity .var))
    ((cascade k).substZero identity) = _
  rw [subst_rename]
  have h : (fun i : Fin 0 => Fin.cases identity LambdaKappa.var (Fin.elim0 i)) =
      (fun i : Fin 0 => LambdaKappa.var i) := funext (fun i => Fin.elim0 i)
  rw [h, subst_variables]
  -- There are no variables to rename in a closed term.
  rfl

/-- A trace that rebuilds an application argument before taking a root rule.
The relation is used here only for cascades whose function is already built. -/
inductive EagerArgTrace (canCopy : {n : Nat} → LambdaKappa n → Prop) {n : Nat} :
    LambdaKappa n → LambdaKappa n → Prop where
  | done (t : LambdaKappa n) : EagerArgTrace canCopy t t
  | root {a b c : LambdaKappa n} :
      EagerStep canCopy a b → EagerArgTrace canCopy b c → EagerArgTrace canCopy a c
  | arg {f a b c : LambdaKappa n} :
      EagerArgTrace canCopy a b → EagerArgTrace canCopy (.app f b) c →
      EagerArgTrace canCopy (.app f a) c

theorem EagerArgTrace.sound {canCopy : {n : Nat} → LambdaKappa n → Prop}
    {n : Nat} {a b : LambdaKappa n} (h : EagerArgTrace canCopy a b)
    (env : Fin n → Observation.Behavior) : denote env a = denote env b := by
  induction h with
  | done => rfl
  | root h _ ih => exact (h.sound env).trans ih
  | @arg f a b c _ _ ihArg ihRest =>
    exact (congrArg (Observation.Behavior.app (denote env f)) ihArg).trans ihRest

private theorem rebuild_cascade (k : Nat) :
    EagerArgTrace IsAffine ((cascade k).substZero identity) (expanded k) := by
  induction k with
  | zero => exact .done _
  | succ k ih =>
    rw [subst_cascade_succ]
    exact .arg ih (.root (.beta (.inr (expanded_isAffine k))) (.done _))

private theorem nodes_cascade (k : Nat) : nodes (cascade k) = 8 * k + 6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 1 + nodes (duplicator.rename Fin.elim0 : LambdaKappa 1) + nodes (cascade k) = _
    rw [nodes_rename, ih]
    change 1 + 7 + (8 * k + 6) = _
    omega

private theorem nodes_expanded (k : Nat) : nodes (expanded k) + 4 = 6 * 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nodes (pairCopies (expanded k)) + 4 = _
    rw [nodes_pairCopies, Nat.pow_succ]
    omega

/-- With uncapped affine copying, one outer beta can trigger a chain of
root beta contractions while rebuilding its argument spine. The input has
`8 * k + 10` nodes and the output has `6 * 2 ^ (k + 1) - 4` nodes. -/
theorem eager_affine_exponential (k : Nat) :
    ∃ (body : LambdaKappa 1) (out : LambdaKappa 0),
      ¬ IsAffine body ∧
      EagerArgTrace IsAffine (.app (.lam body) identity) out ∧
      nodes (.app (.lam body) identity) = 8 * k + 10 ∧
      nodes out + 4 = 6 * 2 ^ (k + 1) := by
  refine ⟨cascade k, expanded k, cascade_not_affine k,
    .root (.beta (.inr (by trivial))) (rebuild_cascade k), ?_, nodes_expanded k⟩
  change 1 + (1 + nodes (cascade k)) + 2 = _
  rw [nodes_cascade]
  omega

end Hstar.LambdaKappa
