module

public import Hstar.LambdaKappa.EagerConstructors

/-!
# Exponential expanded size under a fixed affine copy cap

Each stage substitutes two small applications for two variables. Both
applications use the same two surrounding variables. The two substitutions
therefore double both occurrence counts as the constructor unwinds,
without ever copying the expanded intermediate result.
-/

@[expose] public section

namespace Hstar.LambdaKappa

private def repeated {n : Nat} (x y : LambdaKappa n) : Nat → LambdaKappa n
  | 0 => .app x y
  | k + 1 => .app (repeated x y k) (repeated x y k)

private def finish {n : Nat} (x y : LambdaKappa n) (k : Nat) : LambdaKappa n :=
  .app (repeated x y k) .top

private theorem subst_repeated {n m : Nat} (σ : Fin n → LambdaKappa m)
    (x y : LambdaKappa n) (k : Nat) :
    (repeated x y k).subst σ = repeated (x.subst σ) (y.subst σ) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeated, subst, ih]

private theorem subst_finish {n m : Nat} (σ : Fin n → LambdaKappa m)
    (x y : LambdaKappa n) (k : Nat) :
    (finish x y k).subst σ = finish (x.subst σ) (y.subst σ) k := by
  simp only [finish, subst, subst_repeated]

private theorem repeated_twice {n : Nat} (x y : LambdaKappa n) (k : Nat) :
    repeated (.app x y) (.app x y) k = repeated x y (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change LambdaKappa.app (repeated (.app x y) (.app x y) k)
      (repeated (.app x y) (.app x y) k) =
      LambdaKappa.app (repeated x y (k + 1)) (repeated x y (k + 1))
    rw [ih]

private theorem count_finish_pos {n : Nat} (v : Fin n) (x y : LambdaKappa n) (k : Nat)
    (h : 0 < varCount v x + varCount v y) : 0 < varCount v (finish x y k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change 0 < varCount v (repeated x y k) + varCount v (repeated x y k) + 0
    change 0 < varCount v (repeated x y k) + 0 at ih
    omega

private theorem eagerLam_finish {n : Nat} (x y : LambdaKappa (n + 1)) (k : Nat)
    (h : 0 < varCount 0 x + varCount 0 y) :
    eagerLam (finish x y k) = .lam (finish x y k) := by
  rw [eagerLam.eq_def, ite_eq_right (Nat.ne_of_gt (count_finish_pos 0 x y k h))]
  rfl

variable {copy : {n : Nat} → LambdaKappa n → Bool}

private theorem root_neutral {n : Nat} (f a : LambdaKappa n) (h : isNeutral f = true) :
    eagerAppRoot copy f a = none := by
  cases f with
  | var | app => rfl
  | bot | top | join | kon | lam => cases h

private theorem build_finish {n : Nat} (x y : LambdaKappa n) (k : Nat)
    (hx : EagerBuild copy x x) (hy : EagerBuild copy y y) (hn : isNeutral x = true) :
    EagerBuild copy (finish x y k) (finish x y k) := by
  have hr : EagerBuild copy (repeated x y k) (repeated x y k) ∧
      isNeutral (repeated x y k) = true := by
    induction k with
    | zero => exact ⟨.appKeep hx hy (root_neutral x y hn), hn⟩
    | succ k ih => exact ⟨.appKeep ih.1 ih.1 (root_neutral _ _ ih.2), ih.2⟩
  exact .appKeep hr.1 .top (root_neutral _ _ hr.2)

private theorem build_selected_beta {n : Nat} {f a out : LambdaKappa n}
    {b : LambdaKappa (n + 1)} (hf : EagerBuild copy f (.lam b))
    (ha : EagerBuild copy a a) (hc : copy a = true) (hb : EagerBuild copy (b.substZero a) out) :
    EagerBuild copy (.app f a) out := by
  have h : eagerAppRoot copy (.lam b) a = some ⟨_, .beta (.inr hc)⟩ := by
    simp [eagerAppRoot, hc]
  exact .appStep hf ha h hb

private def pair (n : Nat) : LambdaKappa (n + 2) := .app (.var 0) (.var 1)

private def pairShift (n : Nat) : LambdaKappa (n + 3) := .app (.var 1) (.var 2)

private def source : (n k : Nat) → LambdaKappa (n + 2)
  | _, 0 => finish (.var 0) (.var 1) 0
  | n, k + 1 => .app (.lam (.app (.lam (source (n + 2) k)) (pairShift n))) (pair n)

private theorem build_source
    (hc : ∀ n, copy (pair n) = true ∧ copy (pairShift n) = true)
    (n k : Nat) : EagerBuild copy (source n k) (finish (.var 0) (.var 1) k) := by
  induction k generalizing n with
  | zero => exact build_finish _ _ _ (.var 0) (.var 1) rfl
  | succ k ih =>
    have hf₁ : EagerBuild copy (.lam (source (n + 2) k))
        (.lam (finish (.var 0) (.var 1) k : LambdaKappa (n + 4))) := by
      conv_rhs => rw [← eagerLam_finish _ _ _ (by simp [varCount])]
      exact .lam (ih (n + 2))
    have ha₁ : EagerBuild copy (pairShift n) (pairShift n) := .appKeep (.var 1) (.var 2) rfl
    have hb₁ : EagerBuild copy ((finish (.var 0) (.var 1) k).substZero (pairShift n))
        (finish (pairShift n) (.var 0) k) := by
      rw [substZero, subst_finish]
      exact build_finish _ _ _ ha₁ (.var 0) rfl
    have hr := build_selected_beta hf₁ ha₁ (hc n).2 hb₁
    have hf₂ : EagerBuild copy (.lam (.app (.lam (source (n + 2) k)) (pairShift n)))
        (.lam (finish (pairShift n) (.var 0) k)) := by
      conv_rhs => rw [← eagerLam_finish _ _ _ (by simp [varCount])]
      exact .lam hr
    have ha₂ : EagerBuild copy (pair n) (pair n) := .appKeep (.var 0) (.var 1) rfl
    have hb₂ : EagerBuild copy ((finish (pairShift n) (.var 0) k).substZero (pair n))
        (finish (.var 0) (.var 1) (k + 1)) := by
      rw [substZero, subst_finish]
      change EagerBuild copy (finish (pair n) (pair n) k) _
      unfold finish pair
      rw [repeated_twice]
      exact build_finish _ _ _ (.var 0) (.var 1) rfl
    exact build_selected_beta hf₂ ha₂ (hc n).1 hb₂

private theorem nodes_source (n k : Nat) : nodes (source n k) = 10 * k + 5 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change 1 + (1 + (1 + (1 + nodes (source (n + 2) k)) + 3)) + 3 = _
    rw [ih]
    omega

private theorem nodes_repeated {n : Nat} (x y : LambdaKappa n) (k : Nat) :
    nodes (repeated x y k) + 1 = 2 ^ k * (2 + nodes x + nodes y) := by
  induction k with
  | zero =>
    change (1 + nodes x + nodes y) + 1 = _
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
  | succ k ih =>
    change (1 + nodes (repeated x y k) + nodes (repeated x y k)) + 1 = _
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, ← ih, Nat.two_mul]
    omega

private theorem isAffine_pair {n : Nat} (i j : Fin n) (hne : i ≠ j) :
    IsAffine (.app (.var i) (.var j)) := by
  refine ⟨trivial, trivial, fun v => ?_⟩
  by_cases hi : v = i
  · subst v
    simp [varCount, hne]
  · by_cases hj : v = j <;> simp [varCount, hi, hj, Ne.symm hne]

/-- Scoped subterms in preorder, with one entry per occurrence in the
expanded tree. A covering list bounds the distinct scoped subterms. -/
def scopedSubterms {n : Nat} (t : LambdaKappa n) : List (Sigma LambdaKappa) :=
  ⟨n, t⟩ ::
    match t with
    | .lam body => scopedSubterms body
    | .kon body => scopedSubterms body
    | .app a b | .join a b => scopedSubterms a ++ scopedSubterms b
    | .var _ | .top | .bot => []

private theorem mem_repeated_subterms {n : Nat} (i j : Fin n) (k : Nat)
    (u : Sigma LambdaKappa) (h : u ∈ scopedSubterms (repeated (.var i) (.var j) k)) :
    u = ⟨n, .var i⟩ ∨ u = ⟨n, .var j⟩ ∨
      ∃ l ≤ k, u = ⟨n, repeated (.var i) (.var j) l⟩ := by
  induction k with
  | zero =>
    change u ∈ [⟨n, .app (.var i) (.var j)⟩, ⟨n, .var i⟩, ⟨n, .var j⟩] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact .inr (.inr ⟨0, Nat.le_refl _, h⟩)
    · exact .inl h
    · exact .inr (.inl h)
  | succ k ih =>
    rw [repeated, scopedSubterms, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact .inr (.inr ⟨k + 1, Nat.le_refl _, h⟩)
    · rcases ih h with h | h | ⟨l, hl, he⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨l, Nat.le_trans hl (Nat.le_succ _), he⟩)
    · rcases ih h with h | h | ⟨l, hl, he⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨l, Nat.le_trans hl (Nat.le_succ _), he⟩)

private theorem cover_finish {n : Nat} (i j : Fin n) (k : Nat) :
    ∃ cover : List (Sigma LambdaKappa), cover.length = k + 5 ∧
      ∀ t ∈ scopedSubterms (finish (.var i) (.var j) k), t ∈ cover := by
  let levels := (List.range (k + 1)).map (fun l => (⟨n, repeated (.var i) (.var j) l⟩ :
    Sigma LambdaKappa))
  refine ⟨⟨n, finish (.var i) (.var j) k⟩ :: ⟨n, .top⟩ :: ⟨n, .var i⟩ :: ⟨n, .var j⟩ ::
    levels, ?_, ?_⟩
  · simp [levels]
  · intro u hu
    unfold finish at hu
    rw [scopedSubterms, List.mem_cons, List.mem_append] at hu
    rcases hu with h | h | h
    · exact List.mem_cons.mpr (.inl h)
    · rcases mem_repeated_subterms i j k u h with rfl | rfl | ⟨l, hl, rfl⟩
      · simp
      · simp
      · apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ _)))
        exact List.mem_map.mpr ⟨l, List.mem_range.mpr (Nat.lt_succ_of_le hl), rfl⟩
    · change u ∈ [⟨n, .top⟩] at h
      exact List.mem_cons_of_mem _ ((List.mem_singleton.mp h) ▸ List.mem_cons_self)

/-- A fixed cap admitting the applications of indices zero to one and one
to two already permits exponential expanded size. The family has two free
variables and uses only neutral applications and ordinary beta. -/
theorem eager_capped_exponential (w : Weights) {cap : Nat}
    (hcap : w.app + 2 * w.varZero + 3 * w.varSucc ≤ cap) (k : Nat) :
    ∃ (t u : LambdaKappa 2), EagerBuild (cappedAffineCopy w cap) t u ∧
      nodes t = 10 * k + 5 ∧ nodes u = 4 * 2 ^ k + 1 ∧
      ∃ cover : List (Sigma LambdaKappa), cover.length = k + 5 ∧
        ∀ v ∈ scopedSubterms u, v ∈ cover := by
  refine ⟨source 0 k, finish (.var 0) (.var 1) k, build_source (fun n => ?_) 0 k, nodes_source 0 k,
    ?_, cover_finish 0 1 k⟩
  · have ha (i j : Fin (n + 2)) (h : i ≠ j) : isAffine (.app (.var i) (.var j)) = true :=
      (isAffine_eq_true _).mpr (isAffine_pair i j h)
    have hb (i j : Fin (n + 3)) (h : i ≠ j) : isAffine (.app (.var i) (.var j)) = true :=
      (isAffine_eq_true _).mpr (isAffine_pair i j h)
    have h₁ := ha 0 1 (by intro he; cases congrArg Fin.val he)
    have h₂ := hb 1 2 (by intro he; cases congrArg Fin.val he)
    simp only [pair, pairShift, cappedAffineCopy, h₁, h₂, Bool.true_and]
    refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
    · change w.app + (w.varZero + 0 * w.varSucc) + (w.varZero + 1 * w.varSucc) ≤ cap
      omega
    · change w.app + (w.varZero + 1 * w.varSucc) + (w.varZero + 2 * w.varSucc) ≤ cap
      omega
  · have h := nodes_repeated (.var 0 : LambdaKappa 2) (.var 1) k
    change nodes (repeated (.var 0 : LambdaKappa 2) (.var 1) k) + 1 = 2 ^ k * 4 at h
    change 1 + nodes (repeated (.var 0 : LambdaKappa 2) (.var 1) k) + 1 = _
    rw [Nat.mul_comm 4]
    omega

end Hstar.LambdaKappa
