module

public import Hstar.LambdaKappa.EagerConstructors
import Hstar.LambdaKappa.EagerJoinBound

/-!
# Termination for atoms-only eager construction with joins

Every scoped lambda-kappa term, including arbitrary binary joins, has a
completed atoms-only eager build.

The proof uses lexicographic well-founded induction on
`(joinCount t, projectionSize t)`:
- `join` and `appJoin` strictly decrease `joinCount` on both branches.
- `kon`, `lam`, `app` children, `appBot`, `appTop`, `appKon`, `beta`, and
  `betaKon`'s inner application strictly decrease `projectionSize` without
  increasing `joinCount`.
- `betaLeft` reduces its left child (an application) and right child at
  strictly smaller `projectionSize`; if the rebuilt left child is a lambda,
  a structural invariant on completed application builds shows that either
  its `joinCount` or its `projectionSize` dropped strictly.
- `betaRight` recurses on its rebuilt head `g1`, whose `projectionSize` is
  strictly smaller than that of the original lambda head, via an inner
  induction on `projectionSize g`.
-/

namespace Hstar.LambdaKappa

private theorem atomsOnly_affine {n : Nat} (a : LambdaKappa n) (h : atomsOnly a = true) :
    IsAffine a := by
  cases a with
  | var | bot | top => trivial
  | app | join | kon | lam => cases h

private theorem atomsOnly_projectionSize {n : Nat} (a : LambdaKappa n) (h : atomsOnly a = true) :
    projectionSize a ≤ 1 := by
  cases a with
  | var | bot | top => exact Nat.le_refl _
  | app | join | kon | lam => cases h

private theorem projectionSize_pos {n : Nat} (t : LambdaKappa n) : 0 < projectionSize t := by
  induction t with
  | var | bot | top => exact Nat.zero_lt_one
  | kon | lam | app => simp only [projectionSize]; omega
  | join _ _ ihl _ => simp only [projectionSize]; omega

private theorem joinCount_dropZero {n : Nat} (b : LambdaKappa (n + 1)) :
    joinCount b.dropZero = joinCount b := by
  simp [dropZero, joinCount_substZero, joinCount]

private theorem projectionSize_dropZero_le {n : Nat} (b : LambdaKappa (n + 1)) :
    projectionSize b.dropZero ≤ projectionSize b := by
  simpa [dropZero, projectionSize] using projectionSize_substZero_le b (.bot : LambdaKappa n)

private theorem projectionSize_beta_lt {n : Nat} {b : LambdaKappa (n + 1)} {a : LambdaKappa n}
    (h : varCount 0 b ≤ 1 ∨ atomsOnly a = true) :
    projectionSize (b.substZero a) < projectionSize (.app (.lam b) a) := by
  have hs := projectionSize_substZero_le b a
  rcases h with h | h
  · have hm := Nat.mul_le_mul_right (projectionSize a - 1) h
    simp only [projectionSize, Nat.one_mul] at *
    omega
  · have ha := atomsOnly_projectionSize a h
    have hz : projectionSize a - 1 = 0 := by omega
    rw [hz, Nat.mul_zero, Nat.add_zero] at hs
    simp only [projectionSize]
    omega

private theorem isConst_joinConstants {n : Nat} (l r : LambdaKappa n)
    (hl : isConst l = true) (hr : isConst r = true) : isConst (joinConstants l r) = true := by
  cases l <;> cases r <;> simp_all [joinConstants, isConst]

private theorem isConst_eagerKon {n : Nat} (t : LambdaKappa n) : isConst (eagerKon t) = true := by
  induction t with
  | join l r ihl ihr => exact isConst_joinConstants _ _ ihl ihr
  | var | bot | top | app | lam | kon => rfl

private theorem joinCount_lamStep_le {n : Nat} {body : LambdaKappa (n + 1)} {a out : LambdaKappa n}
    (h : EagerStep (fun u => atomsOnly u = true) (.app (.lam body) a) out) :
    joinCount out ≤ joinCount (.lam body) + joinCount a := by
  cases h with
  | beta hb =>
    rw [joinCount_substZero]
    simp only [joinCount]
    rcases hb with h1 | ha
    · have hm := Nat.mul_le_mul_right (joinCount a) h1
      rw [Nat.one_mul] at hm
      omega
    · rw [(atomsOnly_affine a ha).joinCount_eq_zero]
      omega
  | betaKon =>
    simp only [joinCount]
    omega
  | betaLeft | betaRight =>
    simp only [joinCount, joinCount_dropZero]
    omega

private theorem projectionSize_lamStep_le {n : Nat} {body : LambdaKappa (n + 1)}
    {a out : LambdaKappa n}
    (h : EagerStep (fun u => atomsOnly u = true) (.app (.lam body) a) out) :
    projectionSize out ≤ 1 + projectionSize (.lam body) + projectionSize a := by
  cases h with
  | beta hb =>
    have hlt := projectionSize_beta_lt hb
    simp only [projectionSize] at hlt ⊢
    omega
  | betaKon =>
    simp only [projectionSize]
    omega
  | @betaLeft _ x _ _ =>
    have hdrop := projectionSize_dropZero_le x
    simp only [projectionSize]
    omega
  | @betaRight f _ _ _ =>
    have hdrop := projectionSize_dropZero_le f
    simp only [projectionSize]
    omega

/-- Any completed atoms-only eager build of an application that produces a
lambda must strictly decrease either `joinCount` or `projectionSize`. -/
private theorem EagerBuild.app_lam_lt {n : Nat} {t u : LambdaKappa n}
    (h : EagerBuild atomsOnly t u) :
    ∀ {f a : LambdaKappa n} {body : LambdaKappa (n + 1)},
      t = .app f a → u = .lam body →
      joinCount u < joinCount t ∨ projectionSize u < projectionSize t := by
  induction h with
  | var | bot | top | kon | lam | join =>
    intro _ _ _ ht
    cases ht
  | appKeep =>
    intro _ _ _ _ hu
    cases hu
  | @appStep _ f a g b out r hf ha _ hrec _ _ ihrec =>
    intro f' a' body ht hu
    cases ht
    rcases r with ⟨rval, hr⟩
    have hgj := hf.joinCount_le atomsOnly_affine
    have hbj := ha.joinCount_le atomsOnly_affine
    have hgp := hf.projectionSize_le atomsOnly_projectionSize
    have hbp := ha.projectionSize_le atomsOnly_projectionSize
    have hrj := hrec.joinCount_le atomsOnly_affine
    have hrp := hrec.projectionSize_le atomsOnly_projectionSize
    cases hr with
    | appBot | appTop | appKon =>
      right
      simp only [projectionSize] at hgp hbp hrp ⊢
      omega
    | @beta k x hb =>
      right
      have hlt := projectionSize_beta_lt hb
      simp only [projectionSize] at hgp hbp hrp hlt ⊢
      omega
    | betaKon =>
      cases hrec with
      | @kon _ _ b' _ =>
        have hc := isConst_eagerKon b'
        rw [hu] at hc
        cases hc
    | @betaLeft l x _ _ =>
      rcases ihrec rfl hu with hj | hp
      · left
        simp only [joinCount, joinCount_dropZero] at hgj hbj hj ⊢
        omega
      · right
        have hdrop := projectionSize_dropZero_le x
        simp only [projectionSize] at hgp hbp hp ⊢
        omega
    | @betaRight l x _ _ =>
      rcases ihrec rfl hu with hj | hp
      · left
        simp only [joinCount, joinCount_dropZero] at hgj hbj hj ⊢
        omega
      · right
        have hdrop := projectionSize_dropZero_le l
        simp only [projectionSize] at hgp hbp hp ⊢
        omega
    | appJoin =>
      cases hrec with
      | @join _ _ _ x y hx hy =>
        left
        have hxj := hx.joinCount_le atomsOnly_affine
        have hyj := hy.joinCount_le atomsOnly_affine
        cases x <;> cases y <;> simp only [joinConstants] at hu <;> try cases hu
        · simp only [joinCount, joinConstants] at hgj hbj hyj ⊢
          omega
        · simp only [joinCount, joinConstants] at hgj hbj hxj ⊢
          omega

private abbrev BuildRank := Nat × Nat

private def buildRank {n : Nat} (t : LambdaKappa n) : BuildRank :=
  (joinCount t, projectionSize t)

private abbrev RankLT : BuildRank → BuildRank → Prop :=
  Prod.Lex Nat.lt Nat.lt

private theorem rankLT_wf : WellFounded RankLT :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

private theorem rankLT_of_le_lt {j₁ p₁ j₂ p₂ : Nat} (hj : j₁ ≤ j₂) (hp : p₁ < p₂) :
    RankLT (j₁, p₁) (j₂, p₂) := by
  unfold RankLT
  rw [Prod.lex_def]
  by_cases h : j₁ < j₂
  · exact .inl h
  · exact .inr ⟨by omega, hp⟩

private theorem rankLT_of_lt_or_lt {j₁ p₁ j₂ p₂ : Nat} (hj : j₁ ≤ j₂)
    (hlt : j₁ < j₂ ∨ p₁ < p₂) : RankLT (j₁, p₁) (j₂, p₂) := by
  unfold RankLT
  rw [Prod.lex_def]
  rcases hlt with h | h
  · exact .inl h
  · by_cases hj' : j₁ < j₂
    · exact .inl hj'
    · exact .inr ⟨by omega, h⟩

private def castBuild {n : Nat} {a b : LambdaKappa n} (h : a = b)
    (res : { u // EagerBuild atomsOnly b u }) : { u // EagerBuild atomsOnly a u } :=
  ⟨res.1, h ▸ res.2⟩

private def buildBetaLeftStep {K P n : Nat}
    (outer : ∀ {m : Nat} (t : LambdaKappa m), RankLT (buildRank t) (K, P) →
      { u // EagerBuild atomsOnly t u })
    {l x : LambdaKappa (n + 1)} {b leftVal rightVal : LambdaKappa n}
    (hleftBuild : EagerBuild atomsOnly (.app (.lam l) b) leftVal)
    (hrightBuild : EagerBuild atomsOnly x.dropZero rightVal)
    (hK : joinCount l + joinCount x + joinCount b ≤ K)
    (hP : 1 + (1 + (1 + projectionSize l + projectionSize x)) + projectionSize b ≤ P)
    (r2 : { t // EagerStep (fun u => atomsOnly u = true) (.app leftVal rightVal) t })
    (hr2 : eagerAppRoot atomsOnly leftVal rightVal = some r2) :
    { out // EagerBuild atomsOnly r2.val out } :=
  have hlj := hleftBuild.joinCount_le atomsOnly_affine
  have hrj := hrightBuild.joinCount_le atomsOnly_affine
  have hlp := hleftBuild.projectionSize_le atomsOnly_projectionSize
  have hrp := hrightBuild.projectionSize_le atomsOnly_projectionSize
  have hdropP := projectionSize_dropZero_le x
  have hK2 : joinCount leftVal + joinCount rightVal ≤ K := by
    simp only [joinCount, joinCount_dropZero] at hlj hrj
    omega
  have hP2 : 1 + projectionSize leftVal + projectionSize rightVal ≤ P := by
    simp only [projectionSize] at hlp hrp
    omega
  match leftVal with
  | .var _ | .app .. => by simp [eagerAppRoot] at hr2
  | .bot =>
    have hv2 : r2.val = .bot := by
      simp only [eagerAppRoot, Option.some.injEq] at hr2
      exact congrArg Subtype.val hr2.symm
    castBuild hv2 <| outer .bot (rankLT_of_le_lt (Nat.zero_le _) (by
      have hp := projectionSize_pos rightVal
      simp only [projectionSize] at hP2 ⊢
      omega))
  | .top =>
    have hv2 : r2.val = .top := by
      simp only [eagerAppRoot, Option.some.injEq] at hr2
      exact congrArg Subtype.val hr2.symm
    castBuild hv2 <| outer .top (rankLT_of_le_lt (Nat.zero_le _) (by
      have hp := projectionSize_pos rightVal
      simp only [projectionSize] at hP2 ⊢
      omega))
  | .kon k' =>
    have hv2 : r2.val = k' := by
      simp only [eagerAppRoot, Option.some.injEq] at hr2
      exact congrArg Subtype.val hr2.symm
    castBuild hv2 <| outer k' (rankLT_of_le_lt
      (by simp only [joinCount] at hK2; omega)
      (by
        have hp := projectionSize_pos rightVal
        simp only [projectionSize] at hP2
        omega))
  | .join l' r' =>
    have hv2 : r2.val = .join (.app l' rightVal) (.app r' rightVal) := by
      simp only [eagerAppRoot] at hr2
      split at hr2
      · simp only [Option.some.injEq] at hr2
        exact congrArg Subtype.val hr2.symm
      · cases hr2
    let lhs2 := outer (.app l' rightVal) (Prod.Lex.left _ _ (by
      change joinCount l' + joinCount rightVal < K
      simp only [joinCount] at hK2
      omega))
    let rhs2 := outer (.app r' rightVal) (Prod.Lex.left _ _ (by
      change joinCount r' + joinCount rightVal < K
      simp only [joinCount] at hK2
      omega))
    castBuild hv2 ⟨joinConstants lhs2.1 rhs2.1, .join lhs2.2 rhs2.2⟩
  | .lam body' =>
    outer r2.val (by
      have hlt := hleftBuild.app_lam_lt rfl rfl
      have hstepJ := joinCount_lamStep_le r2.property
      have hstepP := projectionSize_lamStep_le r2.property
      simp only [joinCount, joinCount_dropZero, projectionSize] at hlt hlj hrj hlp hrp
      simp only [joinCount, projectionSize] at hstepJ hstepP
      exact rankLT_of_lt_or_lt (by omega) (by omega))

private def buildStep {K P : Nat}
    (outer : ∀ {m : Nat} (t : LambdaKappa m), RankLT (buildRank t) (K, P) →
      { u // EagerBuild atomsOnly t u }) :
    ∀ (pg : Nat) {n : Nat} (g b : LambdaKappa n),
      projectionSize g = pg →
      joinCount g + joinCount b ≤ K →
      1 + projectionSize g + projectionSize b ≤ P →
      ∀ (r : { t // EagerStep (fun u => atomsOnly u = true) (.app g b) t }),
        eagerAppRoot atomsOnly g b = some r →
        { out // EagerBuild atomsOnly r.val out } :=
  Nat.lt_wfRel.wf.fix fun pg inner =>
    fun {n} g b hpg hK hP r hr =>
      match g with
      | .var _ | .app .. => by simp [eagerAppRoot] at hr
      | .bot =>
        have hval : r.val = .bot := by
          simp only [eagerAppRoot, Option.some.injEq] at hr
          exact congrArg Subtype.val hr.symm
        castBuild hval <| outer .bot (rankLT_of_le_lt (Nat.zero_le _) (by
          have hpb := projectionSize_pos b
          simp only [projectionSize] at hP ⊢
          omega))
      | .top =>
        have hval : r.val = .top := by
          simp only [eagerAppRoot, Option.some.injEq] at hr
          exact congrArg Subtype.val hr.symm
        castBuild hval <| outer .top (rankLT_of_le_lt (Nat.zero_le _) (by
          have hpb := projectionSize_pos b
          simp only [projectionSize] at hP ⊢
          omega))
      | .kon k =>
        have hval : r.val = k := by
          simp only [eagerAppRoot, Option.some.injEq] at hr
          exact congrArg Subtype.val hr.symm
        castBuild hval <| outer k (rankLT_of_le_lt
          (by simp only [joinCount] at hK; omega)
          (by have hpb := projectionSize_pos b; simp only [projectionSize] at hP; omega))
      | .join l r' =>
        have hval : r.val = .join (.app l b) (.app r' b) := by
          simp only [eagerAppRoot] at hr
          split at hr
          · simp only [Option.some.injEq] at hr
            exact congrArg Subtype.val hr.symm
          · cases hr
        let lhs := outer (.app l b) (Prod.Lex.left _ _ (by
          change joinCount l + joinCount b < K
          simp only [joinCount] at hK
          omega))
        let rhs := outer (.app r' b) (Prod.Lex.left _ _ (by
          change joinCount r' + joinCount b < K
          simp only [joinCount] at hK
          omega))
        castBuild hval ⟨joinConstants lhs.1 rhs.1, .join lhs.2 rhs.2⟩
      | .lam body =>
        if hb : varCount 0 body ≤ 1 ∨ atomsOnly b = true then
          have hval : r.val = body.substZero b := by
            simp only [eagerAppRoot, dite_eq_left hb, Option.some.injEq] at hr
            exact congrArg Subtype.val hr.symm
          castBuild hval <| outer (body.substZero b) (rankLT_of_le_lt (by
            rw [joinCount_substZero]
            simp only [joinCount] at hK
            rcases hb with h1 | ha
            · have hm := Nat.mul_le_mul_right (joinCount b) h1
              rw [Nat.one_mul] at hm
              omega
            · rw [(atomsOnly_affine b ha).joinCount_eq_zero]
              omega)
            (by
              have hlt := projectionSize_beta_lt hb
              simp only [projectionSize] at hlt hP
              omega))
        else
          match body with
          | .kon k =>
            have hval : r.val = .kon (.app (.lam k) b) := by
              simp only [eagerAppRoot, dite_eq_right hb, Option.some.injEq] at hr
              exact congrArg Subtype.val hr.symm
            let innerRes := outer (.app (.lam k) b) (rankLT_of_le_lt
              (by simp only [joinCount] at hK ⊢; omega)
              (by simp only [projectionSize] at hP ⊢; omega))
            castBuild hval ⟨eagerKon innerRes.1, .kon innerRes.2⟩
          | .app l x =>
            if hx : varCount 0 x = 0 then
              have hval : r.val = .app (.app (.lam l) b) x.dropZero := by
                simp only [eagerAppRoot, dite_eq_right hb, dite_eq_left hx,
                  Option.some.injEq] at hr
                exact congrArg Subtype.val hr.symm
              let leftRes := outer (.app (.lam l) b) (rankLT_of_le_lt
                (by simp only [joinCount] at hK ⊢; omega)
                (by have hpx := projectionSize_pos x; simp only [projectionSize] at hP ⊢; omega))
              let rightRes := outer x.dropZero (rankLT_of_le_lt
                (by simp only [joinCount, joinCount_dropZero] at hK ⊢; omega)
                (by
                  have hpl := projectionSize_pos l
                  have hpb := projectionSize_pos b
                  have hdrop := projectionSize_dropZero_le x
                  simp only [projectionSize] at hP ⊢
                  omega))
              match hr2 : eagerAppRoot atomsOnly leftRes.1 rightRes.1 with
              | none =>
                castBuild hval ⟨.app leftRes.1 rightRes.1, .appKeep leftRes.2 rightRes.2 hr2⟩
              | some r2 =>
                let outRes := buildBetaLeftStep outer leftRes.2 rightRes.2
                  (by simp only [joinCount] at hK; omega)
                  (by simp only [projectionSize] at hP; omega)
                  r2 hr2
                castBuild hval ⟨outRes.1, .appStep leftRes.2 rightRes.2 hr2 outRes.2⟩
            else if hl : varCount 0 l = 0 then
              have hval : r.val = .app l.dropZero (.app (.lam x) b) := by
                simp only [eagerAppRoot, dite_eq_right hb, dite_eq_right hx, dite_eq_left hl,
                  Option.some.injEq] at hr
                exact congrArg Subtype.val hr.symm
              let leftRes := outer l.dropZero (rankLT_of_le_lt
                (by simp only [joinCount, joinCount_dropZero] at hK ⊢; omega)
                (by
                  have hpx := projectionSize_pos x
                  have hpb := projectionSize_pos b
                  have hdrop := projectionSize_dropZero_le l
                  simp only [projectionSize] at hP ⊢
                  omega))
              let rightRes := outer (.app (.lam x) b) (rankLT_of_le_lt
                (by simp only [joinCount] at hK ⊢; omega)
                (by have hpl := projectionSize_pos l; simp only [projectionSize] at hP ⊢; omega))
              match hr2 : eagerAppRoot atomsOnly leftRes.1 rightRes.1 with
              | none =>
                castBuild hval ⟨.app leftRes.1 rightRes.1, .appKeep leftRes.2 rightRes.2 hr2⟩
              | some r2 =>
                have hlj := leftRes.2.joinCount_le atomsOnly_affine
                have hrj := rightRes.2.joinCount_le atomsOnly_affine
                have hlp := leftRes.2.projectionSize_le atomsOnly_projectionSize
                have hrp := rightRes.2.projectionSize_le atomsOnly_projectionSize
                have hdropP := projectionSize_dropZero_le l
                have hltPg : projectionSize leftRes.1 < pg := by
                  subst hpg
                  simp only [projectionSize] at hlp ⊢
                  omega
                have hK2 : joinCount leftRes.1 + joinCount rightRes.1 ≤ K := by
                  simp only [joinCount, joinCount_dropZero] at hlj hrj hK
                  omega
                have hP2 : 1 + projectionSize leftRes.1 + projectionSize rightRes.1 ≤ P := by
                  simp only [projectionSize] at hlp hrp hP
                  omega
                let outRes :=
                  inner (projectionSize leftRes.1) hltPg leftRes.1 rightRes.1 rfl hK2 hP2 r2 hr2
                castBuild hval ⟨outRes.1, .appStep leftRes.2 rightRes.2 hr2 outRes.2⟩
            else by
              simp only [eagerAppRoot, dite_eq_right hb, dite_eq_right hx, dite_eq_right hl] at hr
              cases hr
          | .var _ | .bot | .top | .lam _ | .join .. => by
            simp only [eagerAppRoot, dite_eq_right hb] at hr
            cases hr

private def buildByRank :
    ∀ (rank : BuildRank) {n : Nat} (t : LambdaKappa n),
      buildRank t = rank → { u // EagerBuild atomsOnly t u } :=
  rankLT_wf.fix fun rank ih =>
    fun {n} t hRank =>
      let outer {m : Nat} (a : LambdaKappa m) (ha : RankLT (buildRank a) rank) :
          { u // EagerBuild atomsOnly a u } :=
        ih (buildRank a) ha a rfl
      match t with
      | .var v => ⟨.var v, .var v⟩
      | .bot => ⟨.bot, .bot⟩
      | .top => ⟨.top, .top⟩
      | .kon a =>
        let res := outer a (by
          rw [← hRank]
          exact Prod.Lex.right _ (show projectionSize a < 1 + projectionSize a by omega))
        ⟨eagerKon res.1, .kon res.2⟩
      | .lam a =>
        let res := outer a (by
          rw [← hRank]
          exact Prod.Lex.right _ (show projectionSize a < 1 + projectionSize a by omega))
        ⟨eagerLam res.1, .lam res.2⟩
      | .join l r =>
        let resL := outer l (by
          rw [← hRank]
          apply Prod.Lex.left
          change joinCount l < 1 + joinCount l + joinCount r
          omega)
        let resR := outer r (by
          rw [← hRank]
          apply Prod.Lex.left
          change joinCount r < 1 + joinCount l + joinCount r
          omega)
        ⟨joinConstants resL.1 resR.1, .join resL.2 resR.2⟩
      | .app f a =>
        let resF := outer f (by
          rw [← hRank]
          exact rankLT_of_le_lt
            (show joinCount f ≤ joinCount f + joinCount a by omega)
            (show projectionSize f < 1 + projectionSize f + projectionSize a by omega))
        let resA := outer a (by
          rw [← hRank]
          exact rankLT_of_le_lt
            (show joinCount a ≤ joinCount f + joinCount a by omega)
            (show projectionSize a < 1 + projectionSize f + projectionSize a by omega))
        match hr : eagerAppRoot atomsOnly resF.1 resA.1 with
        | none => ⟨.app resF.1 resA.1, .appKeep resF.2 resA.2 hr⟩
        | some r =>
          have hfj := resF.2.joinCount_le atomsOnly_affine
          have haj := resA.2.joinCount_le atomsOnly_affine
          have hfp := resF.2.projectionSize_le atomsOnly_projectionSize
          have hap := resA.2.projectionSize_le atomsOnly_projectionSize
          have hK : joinCount resF.1 + joinCount resA.1 ≤ joinCount (.app f a) := by
            simp only [joinCount]; omega
          have hP : 1 + projectionSize resF.1 + projectionSize resA.1 ≤
              projectionSize (.app f a) := by
            simp only [projectionSize]; omega
          let outRes := buildStep (K := joinCount (.app f a)) (P := projectionSize (.app f a))
            (fun a ha => outer a (hRank ▸ ha))
            (projectionSize resF.1) resF.1 resA.1 rfl hK hP r hr
          ⟨outRes.1, .appStep resF.2 resA.2 hr outRes.2⟩

/-- Computable total normalizer for atoms-only eager construction, including joins. -/
public def eagerBuildAtoms {n : Nat} (t : LambdaKappa n) : { u // EagerBuild atomsOnly t u } :=
  buildByRank (buildRank t) t rfl

/-- Every scoped lambda-kappa term has a completed atoms-only eager build. -/
public theorem eagerBuild_atoms_total {n : Nat} (t : LambdaKappa n) :
    ∃ u, EagerBuild atomsOnly t u :=
  ⟨(eagerBuildAtoms t).1, (eagerBuildAtoms t).2⟩

end Hstar.LambdaKappa
