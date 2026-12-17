module

public import Hstar.LambdaKappa.Eager

/-!
# Size of eager substitution and copying

Node count measures the expanded syntax tree. Renaming preserves node count,
although a policy that charges for index successors can change under renaming.
-/

@[expose] public section

namespace Hstar.LambdaKappa

theorem nodes_pos {n : Nat} (t : LambdaKappa n) : 0 < nodes t := by
  cases t <;> simp [nodes, complexity] <;> omega

@[simp] theorem nodes_rename {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m) :
    nodes (t.rename ρ) = nodes t := by
  induction t generalizing m with
  | var | bot | top => simp [nodes, complexity, rename]
  | app f x ihf ihx =>
    change 1 + nodes (f.rename ρ) + nodes (x.rename ρ) = 1 + nodes f + nodes x
    rw [ihf, ihx]
  | join a b iha ihb =>
    change 1 + nodes (a.rename ρ) + nodes (b.rename ρ) = 1 + nodes a + nodes b
    rw [iha, ihb]
  | lam body ih =>
    change 1 + nodes (body.rename (liftRen ρ)) = 1 + nodes body
    rw [ih]
  | kon body ih =>
    change 1 + nodes (body.rename ρ) = 1 + nodes body
    rw [ih]

/-- Substitution when only one input can receive more than a single node. -/
theorem nodes_subst_single {n m : Nat} (t : LambdaKappa n) (v : Fin n)
    (σ : Fin n → LambdaKappa m) (k : Nat)
    (h : ∀ i, nodes (σ i) = 1 + if v = i then k else 0) :
    nodes (t.subst σ) = nodes t + varCount v t * k := by
  induction t generalizing m with
  | var i =>
    rw [subst, h]
    by_cases hv : v = i <;> simp [nodes, complexity, varCount, hv]
  | bot | top => simp [subst, nodes, complexity, varCount]
  | app f x ihf ihx =>
    change 1 + nodes (f.subst σ) + nodes (x.subst σ) =
      1 + nodes f + nodes x + (varCount v f + varCount v x) * k
    rw [ihf v σ h, ihx v σ h, Nat.add_mul]
    omega
  | join a b iha ihb =>
    change 1 + nodes (a.subst σ) + nodes (b.subst σ) =
      1 + nodes a + nodes b + (varCount v a + varCount v b) * k
    rw [iha v σ h, ihb v σ h, Nat.add_mul]
    omega
  | kon body ih =>
    change 1 + nodes (body.subst σ) = 1 + nodes body + varCount v body * k
    rw [ih v σ h]
    omega
  | lam body ih =>
    change 1 + nodes (body.subst (liftSub σ)) = 1 + nodes body + varCount v.succ body * k
    have hlift : ∀ i, nodes (liftSub σ i) = 1 + if v.succ = i then k else 0 := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [liftSub, nodes, complexity, Fin.succ_ne_zero]
      · simp [liftSub, h i]
    rw [ih v.succ (liftSub σ) hlift]
    omega

/-- The exact cost of structural substitution before rebuilding with smart
constructors. Each replaced occurrence adds the argument size minus one. -/
theorem nodes_substZero {n : Nat} (body : LambdaKappa (n + 1)) (a : LambdaKappa n) :
    nodes (body.substZero a) = nodes body + varCount 0 body * (nodes a - 1) := by
  apply nodes_subst_single
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using (Nat.add_sub_of_le (nodes_pos a)).symm
  · simp [nodes, complexity, Ne.symm (Fin.succ_ne_zero i)]

/-- A single ordinary beta contraction strictly shrinks whenever the binder
is used at most once, or the argument occupies a single node. -/
theorem nodes_beta_lt {n : Nat} {body : LambdaKappa (n + 1)} {a : LambdaKappa n}
    (h : varCount 0 body ≤ 1 ∨ nodes a = 1) :
    nodes (body.substZero a) < nodes (.app (.lam body) a) := by
  rw [nodes_substZero]
  change nodes body + varCount 0 body * (nodes a - 1) < 1 + (1 + nodes body) + nodes a
  rcases h with h | h
  · have hb := Nat.mul_le_mul_right (nodes a - 1) h
    rw [Nat.one_mul] at hb
    omega
  · rw [h]
    omega

/-- If every constructor has weight at least one, a complexity cap also caps
the number of nodes. -/
theorem nodes_le_complexity (w : Weights)
    (htop : 0 < w.top) (hbot : 0 < w.bot) (hvar : 0 < w.varZero) (hkon : 0 < w.kon)
    (hlam : 0 < w.lam) (happ : 0 < w.app) (hjoin : 0 < w.join)
    {n : Nat} (t : LambdaKappa n) : nodes t ≤ complexity w t := by
  induction t with
  | bot | top | var => simp only [nodes, complexity, Nat.mul_zero, Nat.add_zero]; omega
  | kon body ih =>
    change 1 + nodes body ≤ w.kon + complexity w body
    omega
  | lam body ih =>
    change 1 + nodes body ≤ w.lam + complexity w body
    omega
  | app f x ihf ihx =>
    change 1 + nodes f + nodes x ≤ w.app + complexity w f + complexity w x
    omega
  | join a b iha ihb =>
    change 1 + nodes a + nodes b ≤ w.join + complexity w a + complexity w b
    omega

theorem nodes_substZero_le_of_complexity (w : Weights)
    (htop : 0 < w.top) (hbot : 0 < w.bot) (hvar : 0 < w.varZero) (hkon : 0 < w.kon)
    (hlam : 0 < w.lam) (happ : 0 < w.app) (hjoin : 0 < w.join)
    {n cap : Nat} (body : LambdaKappa (n + 1)) (a : LambdaKappa n)
    (ha : complexity w a ≤ cap) :
    nodes (body.substZero a) ≤ nodes body + varCount 0 body * (cap - 1) := by
  rw [nodes_substZero]
  have hsize := Nat.le_trans (nodes_le_complexity w htop hbot hvar hkon hlam happ hjoin a) ha
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hsize 1)) _

/-- Even shifting the smallest free index can invalidate a complexity cap
while preserving materialization affinity. -/
theorem capped_affine_shift_counterexample (w : Weights) (h : 0 < w.varSucc) :
    let t : LambdaKappa 1 := .var 0
    IsAffine t ∧ complexity w t ≤ w.varZero ∧
      IsAffine (t.rename Fin.succ) ∧ w.varZero < complexity w (t.rename Fin.succ) := by
  simp [IsAffine, complexity, rename, h]

/-- Application distribution over a join can increase size with an argument
of size one. The heads are free variables. -/
theorem atoms_appJoin_grows :
    ∃ (lhs rhs : LambdaKappa 2),
      EagerStep (fun t => nodes t = 1) lhs rhs ∧ nodes lhs < nodes rhs := by
  refine ⟨.app (.join (.var 0) (.var 1)) (.var 0), _, .appJoin (.inl rfl), ?_⟩
  decide

/-- Self-application is an eager self-loop for policies that admit the
join-free duplicator itself. -/
theorem beta_self_loop {canCopy : {n : Nat} → LambdaKappa n → Prop}
    (h : canCopy (.lam (.app (.var 0) (.var 0)) : LambdaKappa 0)) :
    ∃ t : LambdaKappa 0, EagerStep canCopy t t := by
  let delta : LambdaKappa 0 := .lam (.app (.var 0) (.var 0))
  exact ⟨.app delta delta, .beta (.inr h)⟩

/-- Count the lambda binders that use their argument more than once. -/
def nonlinearBinders {n : Nat} : LambdaKappa n → Nat
  | .var _ | .bot | .top => 0
  | .app f a | .join f a => nonlinearBinders f + nonlinearBinders a
  | .kon b => nonlinearBinders b
  | .lam b => nonlinearBinders b + if 1 < varCount 0 b then 1 else 0

/-- Copying an open affine argument under binders can make the enclosing
binders nonlinear. This rules out the total number of nonlinear binders
as a decreasing measure for eager beta in contexts. -/
theorem affine_beta_increases_nonlinearBinders :
    ∃ a b : LambdaKappa 2, EagerStep IsAffine a b ∧
      nonlinearBinders (.lam (.lam a)) < nonlinearBinders (.lam (.lam b)) := by
  let f : LambdaKappa 2 := .lam (.app (.var 0) (.var 0))
  let x : LambdaKappa 2 := .app (.var 0) (.var 1)
  have h : IsAffine x := ⟨trivial, trivial, by decide⟩
  refine ⟨.app f x, .app x x, .beta (.inr h), ?_⟩
  decide

/-- Allowing a closed join as a copyable argument allows one eager beta to
materialize that join twice, even when the argument's subterms have no
repeated variables. -/
theorem beta_duplicates_join {canCopy : {n : Nat} → LambdaKappa n → Prop}
    (h : canCopy (.join identity (.kon identity))) :
    let a := LambdaKappa.join identity (.kon identity)
    IsAffine identity ∧ IsAffine (.kon identity) ∧
      EagerStep canCopy (.app (.lam (.app (.var 0) (.var 0))) a) (.app a a) :=
  ⟨trivial, trivial, .beta (.inr h)⟩

end Hstar.LambdaKappa
