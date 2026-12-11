module

public import Hstar.LambdaKappa.EagerJoinBound
import Hstar.LambdaKappa.EagerSize

/-!
# Termination for join-free atoms-only construction

Ordinary beta shrinks the tree. Beta that moves a redex under a constant
binder or into one child of an application preserves node count and
shrinks the scope of one lambda. These give a lexicographic measure.
-/

@[expose] public section

namespace Hstar.LambdaKappa

/-- Sum of the sizes of the bodies of all lambda binders. Kappa binds no index. -/
def lambdaBodyNodes {n : Nat} : LambdaKappa n → Nat
  | .var _ | .bot | .top => 0
  | .kon b => lambdaBodyNodes b
  | .lam b => nodes b + lambdaBodyNodes b
  | .app f a | .join f a => lambdaBodyNodes f + lambdaBodyNodes a

private theorem lambdaBodyNodes_rename {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m) :
    lambdaBodyNodes (t.rename ρ) = lambdaBodyNodes t := by
  induction t generalizing m with
  | var | bot | top => rfl
  | kon b ih => exact ih ρ
  | lam b ih => simp only [rename, lambdaBodyNodes, nodes_rename, ih]
  | app f a ihf iha | join f a ihf iha => simp only [rename, lambdaBodyNodes, ihf, iha]

private theorem atom_shape_subst {n m : Nat} (t : LambdaKappa n) (σ : Fin n → LambdaKappa m)
    (h : ∀ v, nodes (σ v) = 1 ∧ lambdaBodyNodes (σ v) = 0) :
    nodes (t.subst σ) = nodes t ∧ lambdaBodyNodes (t.subst σ) = lambdaBodyNodes t := by
  induction t generalizing m with
  | var v => exact h v
  | bot | top => exact ⟨rfl, rfl⟩
  | kon b ih =>
    obtain ⟨hn, hl⟩ := ih σ h
    exact ⟨congrArg (1 + ·) hn, hl⟩
  | lam b ih =>
    have hlift : ∀ v, nodes (liftSub σ v) = 1 ∧ lambdaBodyNodes (liftSub σ v) = 0 := by
      intro v
      refine Fin.cases ⟨rfl, rfl⟩ (fun i => ?_) v
      change nodes ((σ i).rename Fin.succ) = 1 ∧
        lambdaBodyNodes ((σ i).rename Fin.succ) = 0
      rw [nodes_rename, lambdaBodyNodes_rename]
      exact h i
    obtain ⟨hn, hl⟩ := ih (liftSub σ) hlift
    exact ⟨congrArg (1 + ·) hn, congrArg₂ (· + ·) hn hl⟩
  | app f a ihf iha | join f a ihf iha =>
    obtain ⟨hfn, hfl⟩ := ihf σ h
    obtain ⟨han, hal⟩ := iha σ h
    exact ⟨congrArg₂ (fun x y => 1 + x + y) hfn han, congrArg₂ (· + ·) hfl hal⟩

private theorem lambdaBodyNodes_dropZero {n : Nat} (b : LambdaKappa (n + 1)) :
    lambdaBodyNodes b.dropZero = lambdaBodyNodes b := by
  unfold dropZero substZero
  apply (atom_shape_subst b _ ?_).2
  intro i
  exact Fin.cases ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) i

private theorem nodes_dropZero {n : Nat} (b : LambdaKappa (n + 1)) :
    nodes b.dropZero = nodes b := by
  have h := nodes_substZero b (.bot : LambdaKappa n)
  change nodes b.dropZero = nodes b + varCount 0 b * (1 - 1) at h
  simpa using h

private theorem joinCount_dropZero {n : Nat} (b : LambdaKappa (n + 1)) :
    joinCount b.dropZero = joinCount b := by
  simp [dropZero, joinCount_substZero, joinCount]

private def buildRank {n : Nat} (t : LambdaKappa n) : Nat × Nat :=
  (nodes t, lambdaBodyNodes t)

private def RankLE {n m : Nat} (t : LambdaKappa n) (u : LambdaKappa m) : Prop :=
  nodes t ≤ nodes u ∧ (nodes t = nodes u → lambdaBodyNodes t ≤ lambdaBodyNodes u)

private theorem RankLE.refl {n : Nat} (t : LambdaKappa n) : RankLE t t :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

private theorem RankLE.trans {n m k : Nat} {a : LambdaKappa n} {b : LambdaKappa m}
    {c : LambdaKappa k} (hab : RankLE a b) (hbc : RankLE b c) : RankLE a c := by
  obtain ⟨hn₁, hl₁⟩ := hab
  obtain ⟨hn₂, hl₂⟩ := hbc
  exact ⟨by omega, fun h => Nat.le_trans (hl₁ (by omega)) (hl₂ (by omega))⟩

private theorem RankLE.app {n : Nat} {a b x y : LambdaKappa n}
    (h₁ : RankLE a b) (h₂ : RankLE x y) : RankLE (.app a x) (.app b y) := by
  obtain ⟨hn₁, hl₁⟩ := h₁
  obtain ⟨hn₂, hl₂⟩ := h₂
  change 1 + nodes a + nodes x ≤ 1 + nodes b + nodes y ∧
    (1 + nodes a + nodes x = 1 + nodes b + nodes y →
      lambdaBodyNodes a + lambdaBodyNodes x ≤ lambdaBodyNodes b + lambdaBodyNodes y)
  exact ⟨by omega, fun h => Nat.add_le_add (hl₁ (by omega)) (hl₂ (by omega))⟩

private theorem RankLE.kon {n : Nat} {a b : LambdaKappa n}
    (h : RankLE a b) : RankLE (.kon a) (.kon b) := by
  obtain ⟨hn, hl⟩ := h
  change 1 + nodes a ≤ 1 + nodes b ∧
    (1 + nodes a = 1 + nodes b → lambdaBodyNodes a ≤ lambdaBodyNodes b)
  exact ⟨by omega, fun h => hl (by omega)⟩

private theorem RankLE.lam {n : Nat} {a b : LambdaKappa (n + 1)}
    (h : RankLE a b) : RankLE (.lam a) (.lam b) := by
  obtain ⟨hn, hl⟩ := h
  change 1 + nodes a ≤ 1 + nodes b ∧
    (1 + nodes a = 1 + nodes b → nodes a + lambdaBodyNodes a ≤ nodes b + lambdaBodyNodes b)
  exact ⟨by omega, fun h => Nat.add_le_add hn (hl (by omega))⟩

private theorem RankLE.of_lt {n m : Nat} {a : LambdaKappa n} {b : LambdaKappa m}
    (h : Prod.Lex Nat.lt Nat.lt (buildRank a) (buildRank b)) : RankLE a b := by
  rw [Prod.lex_def] at h
  obtain h | ⟨hn, hl⟩ := h
  · exact ⟨Nat.le_of_lt h, fun e => (Nat.ne_of_lt h e).elim⟩
  · exact ⟨Nat.le_of_eq hn, fun _ => Nat.le_of_lt hl⟩

private theorem RankLE.lt_after {n m k : Nat} {a : LambdaKappa n} {b : LambdaKappa m}
    {c : LambdaKappa k} (h : RankLE b c)
    (hl : Prod.Lex Nat.lt Nat.lt (buildRank a) (buildRank b)) :
    Prod.Lex Nat.lt Nat.lt (buildRank a) (buildRank c) := by
  obtain ⟨hn, hs⟩ := h
  rw [Prod.lex_def] at hl ⊢
  change nodes a < nodes b ∨ nodes a = nodes b ∧ lambdaBodyNodes a < lambdaBodyNodes b at hl
  change nodes a < nodes c ∨ nodes a = nodes c ∧ lambdaBodyNodes a < lambdaBodyNodes c
  rcases hl with hl | ⟨he, hl⟩
  · exact .inl (by omega)
  · by_cases hh : nodes b = nodes c
    · exact .inr ⟨he.trans hh, Nat.lt_of_lt_of_le hl (hs hh)⟩
    · exact .inl (by omega)

private theorem rank_eagerKon {n : Nat} (a : LambdaKappa n) (hj : joinCount a = 0) :
    RankLE (eagerKon a) (.kon a) := by
  cases a with
  | var | kon | lam | app => exact .refl _
  | top | bot => exact .of_lt (.left _ _ (show 1 < 2 from Nat.one_lt_succ_succ 0))
  | join l r => simp [joinCount] at hj

private theorem rank_eagerLam {n : Nat} (a : LambdaKappa (n + 1)) (hj : joinCount a = 0) :
    RankLE (eagerLam a) (.lam a) := by
  rw [eagerLam.eq_def]
  split
  · apply (rank_eagerKon a.dropZero ((joinCount_dropZero a).trans hj)).trans
    change 1 + nodes a.dropZero ≤ 1 + nodes a ∧
      (1 + nodes a.dropZero = 1 + nodes a →
        lambdaBodyNodes a.dropZero ≤ nodes a + lambdaBodyNodes a)
    rw [nodes_dropZero, lambdaBodyNodes_dropZero]
    omega
  · cases a with
    | join l r => simp [joinCount] at hj
    | var | kon | lam | top | bot => exact .refl _
    | app f x =>
      cases x with
      | var v =>
        change RankLE (if v = 0 ∧ varCount 0 f = 0 then dropZero f else
          .lam (.app f (.var v))) (.lam (.app f (.var v)))
        split
        · apply RankLE.of_lt
          apply Prod.Lex.left
          change nodes f.dropZero < 1 + (1 + nodes f + 1)
          rw [nodes_dropZero]
          omega
        · exact .refl _
      | bot | top | app | join | kon | lam => exact .refl _

private theorem atomsOnly_nodes {n : Nat} (a : LambdaKappa n) (h : atomsOnly a = true) :
    nodes a = 1 := by
  cases a with
  | var | bot | top => rfl
  | app | join | kon | lam => cases h

private theorem atomsOnly_affine {n : Nat} (a : LambdaKappa n) (h : atomsOnly a = true) :
    IsAffine a := by
  cases a with
  | var | bot | top => trivial
  | app | join | kon | lam => cases h

private theorem rank_joinFree_appStep {n : Nat} {f a r : LambdaKappa n}
    (h : EagerStep (fun t => atomsOnly t = true) (.app f a) r)
    (hj : joinCount (.app f a) = 0) :
    joinCount r = 0 ∧ Prod.Lex Nat.lt Nat.lt (buildRank r) (buildRank (.app f a)) := by
  cases h with
  | appBot | appTop =>
    refine ⟨rfl, .left _ _ ?_⟩
    have := nodes_pos a
    change 1 < 1 + 1 + nodes a
    omega
  | @appKon b a =>
    refine ⟨?_, .left _ _ ?_⟩
    · simp only [joinCount] at hj
      omega
    · change nodes r < 1 + (1 + nodes r) + nodes a
      omega
  | @beta b a h =>
    refine ⟨?_, .left _ _ (nodes_beta_lt (h.imp id (atomsOnly_nodes a)))⟩
    rw [joinCount_substZero]
    simp only [joinCount] at hj
    have hb : joinCount b = 0 := by omega
    have ha : joinCount a = 0 := by omega
    simp [hb, ha]
  | @betaKon b a =>
    refine ⟨hj, ?_⟩
    rw [Prod.lex_def]
    right
    change (1 + (1 + (1 + nodes b) + nodes a)) = (1 + (1 + (1 + nodes b)) + nodes a) ∧
      nodes b + lambdaBodyNodes b + lambdaBodyNodes a <
        1 + nodes b + lambdaBodyNodes b + lambdaBodyNodes a
    omega
  | @betaLeft f x a h =>
    refine ⟨?_, ?_⟩
    · simp only [joinCount, joinCount_dropZero] at *
      omega
    · rw [Prod.lex_def]
      right
      change 1 + (1 + (1 + nodes f) + nodes a) + nodes x.dropZero =
        1 + (1 + (1 + nodes f + nodes x)) + nodes a ∧
        nodes f + lambdaBodyNodes f + lambdaBodyNodes a + lambdaBodyNodes x.dropZero <
          1 + nodes f + nodes x + (lambdaBodyNodes f + lambdaBodyNodes x) + lambdaBodyNodes a
      rw [nodes_dropZero, lambdaBodyNodes_dropZero]
      omega
  | @betaRight f x a h =>
    refine ⟨?_, ?_⟩
    · simp only [joinCount, joinCount_dropZero] at *
      omega
    · rw [Prod.lex_def]
      right
      change 1 + nodes f.dropZero + (1 + (1 + nodes x) + nodes a) =
        1 + (1 + (1 + nodes f + nodes x)) + nodes a ∧
        lambdaBodyNodes f.dropZero + (nodes x + lambdaBodyNodes x + lambdaBodyNodes a) <
          1 + nodes f + nodes x + (lambdaBodyNodes f + lambdaBodyNodes x) + lambdaBodyNodes a
      rw [nodes_dropZero, lambdaBodyNodes_dropZero]
      omega
  | appJoin => simp [joinCount] at hj

private theorem build_atoms_joinFree_rank (rank : Nat × Nat) :
    ∀ {n : Nat} (t : LambdaKappa n), buildRank t = rank → joinCount t = 0 →
      ∃ u, EagerBuild atomsOnly t u ∧ RankLE u t := by
  induction rank using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
  | h rank ih =>
    intro n t hRank hj
    have build {m : Nat} (a : LambdaKappa m)
        (ha : Prod.Lex Nat.lt Nat.lt (buildRank a) (buildRank t)) (hj : joinCount a = 0) :
        ∃ u, EagerBuild atomsOnly a u ∧ RankLE u a :=
      ih (buildRank a) (hRank ▸ ha) a rfl hj
    cases t with
    | var v => exact ⟨.var v, .var v, .refl _⟩
    | bot => exact ⟨.bot, .bot, .refl _⟩
    | top => exact ⟨.top, .top, .refl _⟩
    | join l r => simp [joinCount] at hj
    | kon a =>
      obtain ⟨b, hb, hr⟩ := build a (.left _ _ (show nodes a < 1 + nodes a by omega)) hj
      have hz := hb.joinCount_le atomsOnly_affine
      have hja : joinCount a = 0 := hj
      rw [hja] at hz
      exact ⟨_, .kon hb, (rank_eagerKon b (Nat.eq_zero_of_le_zero hz)).trans hr.kon⟩
    | lam a =>
      obtain ⟨b, hb, hr⟩ := build a (.left _ _ (show nodes a < 1 + nodes a by omega)) hj
      have hz := hb.joinCount_le atomsOnly_affine
      have hja : joinCount a = 0 := hj
      rw [hja] at hz
      exact ⟨_, .lam hb, (rank_eagerLam b (Nat.eq_zero_of_le_zero hz)).trans hr.lam⟩
    | app f a =>
      change joinCount f + joinCount a = 0 at hj
      obtain ⟨g, hg, hgr⟩ := build f
        (.left _ _ (show nodes f < 1 + nodes f + nodes a by omega)) (by omega)
      obtain ⟨b, hb, hbr⟩ := build a
        (.left _ _ (show nodes a < 1 + nodes f + nodes a by omega)) (by omega)
      have he := hgr.app hbr
      cases hr : eagerAppRoot atomsOnly g b with
      | none => exact ⟨_, .appKeep hg hb hr, he⟩
      | some next =>
        have hgf := hg.joinCount_le atomsOnly_affine
        have hba := hb.joinCount_le atomsOnly_affine
        have hz : joinCount (.app g b) = 0 := by simp only [joinCount]; omega
        obtain ⟨hn, hd⟩ := rank_joinFree_appStep next.property hz
        obtain ⟨out, ho, hor⟩ := build next.val (he.lt_after hd) hn
        exact ⟨out, .appStep hg hb hr ho, hor.trans ((RankLE.of_lt hd).trans he)⟩

/-- Every join-free input has a completed atoms-only eager build. -/
theorem eagerBuild_atoms_joinFree {n : Nat} (t : LambdaKappa n) (h : joinCount t = 0) :
    ∃ u, EagerBuild atomsOnly t u := by
  obtain ⟨u, hu, _⟩ := build_atoms_joinFree_rank (buildRank t) t rfl h
  exact ⟨u, hu⟩

end Hstar.LambdaKappa
