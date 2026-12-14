module

public import Hstar.Markov.Ladder
public import Hstar.Markov.ParallelTempering

/-!
# Tagged movement under the flat replica kernel
-/

@[expose] public section

namespace Hstar.ParallelTempering

variable {n : ℕ} {X : Type*} [Fintype X] (C : ReversibleChain X)

private theorem flat_cons (i : Fin n) (l : List (Fin n)) (x y : Fin (n + 1) → X)
    (h : 0 < (sweep (fun _ => C) (fun _ => Function.Embedding.refl X) (i :: l)).step x y) :
    0 < (sweep (fun _ => C) (fun _ => Function.Embedding.refl X) l).step
      (x ∘ Equiv.swap i.castSucc i.succ) y := by
  classical
  let R := joint (fun _ : Fin (n + 1) => C)
  let s := exchange (fun _ : Fin (n + 1) => Function.Embedding.refl X) i.castSucc i.succ
  have e : s x = x ∘ Equiv.swap i.castSucc i.succ := exchange_eq _ _ _ _ _ fun _ => rfl
  have em : R.mass (s x) = R.mass x := by
    rw [e]
    exact Equiv.prod_comp (Equiv.swap i.castSucc i.succ) (fun j => C.mass (x j))
  rw [sweep] at h
  by_contra! hn
  apply h.not_ge
  apply Finset.sum_nonpos
  intro z _
  by_cases he : s x = z
  · subst z
    rw [← e] at hn
    exact mul_nonpos_of_nonneg_of_nonpos (OracleKernel.nonneg ..) hn
  · have hz : (attempt R s (exchange_invol _ _ _)).kernel x z = 0 := by
      apply mul_left_cancel₀ ((attempt R s (exchange_invol _ _ _)).mass_pos x).ne'
      rw [ReversibleChain.mass_mul_kernel]
      simp [attempt, he, em]
    change (attempt R s (exchange_invol _ _ _)).kernel x z * _ ≤ 0
    rw [hz, zero_mul]


private theorem untouched (l : List (Fin n)) (x y : Fin (n + 1) → X) (k : Fin (n + 1))
    (h : 0 < (sweep (fun _ => C) (fun _ => Function.Embedding.refl X) l).step x y)
    (off : ∀ j ∈ l, k ≠ j.castSucc ∧ k ≠ j.succ) : y k = x k := by
  classical
  induction l generalizing x with
  | nil =>
    by_cases e : y = x
    · rw [e]
    · simp [sweep, OracleKernel.deterministic, e] at h
  | cons j l ih =>
    obtain ⟨a, b⟩ := off j List.mem_cons_self
    rw [ih _ (flat_cons C j l x y h) (fun i hi => off i (List.mem_cons_of_mem _ hi))]
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne a b]

private theorem matched (l : List (Fin n)) (x y : Fin (n + 1) → X) (i : Fin n)
    (h : 0 < (sweep (fun _ => C) (fun _ => Function.Embedding.refl X) l).step x y)
    (mem : i ∈ l) (nd : l.Nodup) (par : ∀ j ∈ l, j.val % 2 = i.val % 2) :
    y i.succ = x i.castSucc ∧ y i.castSucc = x i.succ := by
  have off (j : Fin n) (hj : j ≠ i) (hp : j.val % 2 = i.val % 2) :
      (i.succ ≠ j.castSucc ∧ i.succ ≠ j.succ) ∧
      (i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hj ⊢
    omega
  induction l generalizing x with
  | nil => simp at mem
  | cons j l ih =>
    obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
    have step := flat_cons C j l x y h
    have rest := fun k hk => par k (List.mem_cons_of_mem j hk)
    rcases List.mem_cons.mp mem with e | m
    · subst j
      have d := fun k hk => off k (fun he => no (he ▸ hk)) (rest k hk)
      rw [untouched C l _ _ i.succ step (fun k hk => (d k hk).1),
        untouched C l _ _ i.castSucc step (fun k hk => (d k hk).2)]
      simp
    · obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := off j (fun e => no (e.symm ▸ m)) (par j List.mem_cons_self)
      simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne a b,
        Equiv.swap_apply_of_ne_of_ne c d] using ih _ step m nd' rest

/-- Every selected pair exchanges its two states under a flat product law. -/
theorem flat_phase_pair (b : Bool) (x y : Fin (n + 1) → X)
    (h : 0 < (phase (fun _ => C) (fun _ => Function.Embedding.refl X) b).step x y)
    (i : Fin n) (hi : i.val % 2 = b.toNat) :
    y i.succ = x i.castSucc ∧ y i.castSucc = x i.succ := by
  refine matched C _ x y i h (by simp [hi]) (List.nodup_finRange n |>.filter _) ?_
  intro j hj
  exact (beq_iff_eq.mp (List.mem_filter.mp hj).2).trans hi.symm

/-- The current matching points up precisely when the site and phase
have the same parity. -/
def heading (i : Fin (n + 1)) (b : Bool) := decide (i.val % 2 = b.toNat)

/-- Under the flat swap kernel the state at i moves to the site predicted
by the tagged ladder, including both idle boundaries. -/
theorem flat_phase_advance (b : Bool) (x y : Fin (n + 1) → X)
    (h : 0 < (phase (fun _ => C) (fun _ => Function.Embedding.refl X) b).step x y)
    (i : Fin (n + 1)) :
    let z := advance (i, heading i b)
    y z.1 = x i ∧ z.2 = heading z.1 (!b) := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have idle (e : (i.val = n ∧ i.val % 2 = b.toNat) ∨
      (i.val = 0 ∧ i.val % 2 ≠ b.toNat)) : y i = x i := by
    apply untouched C _ _ _ _ h
    intro j hj
    have hj' : j.val % 2 = b.toNat := beq_iff_eq.mp (List.mem_filter.mp hj).2
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  constructor
  · by_cases hp : i.val % 2 = b.toNat
    · simp only [advance, heading, hp, decide_true, ↓reduceIte]
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have e : site n (i.val + 1) = j.succ := Fin.ext (min_eq_left hi)
        rw [e]
        exact (flat_phase_pair C b x y h j hp).1
      · rw [show site n (i.val + 1) = i from Fin.ext (by simp only [site]; omega)]
        exact idle (.inl ⟨by omega, hp⟩)
    · simp only [advance, heading, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i.val = 0
      · rw [show site n (i.val - 1) = i from Fin.ext (by simp only [site]; omega)]
        exact idle (.inr ⟨hi, hp⟩)
      · let j : Fin n := ⟨i.val - 1, by omega⟩
        have e : site n (i.val - 1) = j.castSucc := Fin.ext (min_eq_left (by omega))
        have k : j.succ = i := Fin.ext (by simp only [j, Fin.val_succ]; omega)
        have hj : j.val % 2 = b.toNat := by simp only [j]; omega
        rw [e, (flat_phase_pair C b x y h j hj).2, k]
  · cases b <;> simp only [heading, advance, Bool.toNat_false, Bool.toNat_true,
      Bool.not_true, Bool.not_false, decide_eq_true_eq] <;> split <;>
      rw [Bool.eq_iff_iff] <;> simp only [site, decide_eq_true_eq] <;>
      constructor
    all_goals first | (intro he; apply decide_eq_true; omega) | (intro he; have := of_decide_eq_true he; omega)

end Hstar.ParallelTempering
