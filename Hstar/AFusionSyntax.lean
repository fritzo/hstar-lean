module

public import Hstar.AApplications
import Hstar.AReduction
public import Hstar.ScopedExpr
public import Hstar.PolynomialCasts

/-!
# A fusion grammar stable under copying beta steps

The two distinguished free variables may occur only as R (S body).
Ordinary variables, application, joins, lambda and kappa are unrestricted.
In particular a beta step may copy arbitrarily many such sandwiches.
The finite grammar is a sufficient syntax certificate, not a complete
test for semantic fusion or the literature's well-splitness criterion.
-/

@[expose] public section

namespace Hstar.AFusionSyntax

open Observation (Behavior)
open Observation.Behavior

inductive Fused : {n : Nat} → Fin n → Fin n → LambdaKappa n → Prop where
  | var {n} {r s i : Fin n} : i ≠ r → i ≠ s → Fused r s (.var i)
  | bot {n} {r s : Fin n} : Fused r s .bot
  | top {n} {r s : Fin n} : Fused r s .top
  | app {n} {r s : Fin n} {f x} : Fused r s f → Fused r s x → Fused r s (.app f x)
  | join {n} {r s : Fin n} {x y} : Fused r s x → Fused r s y → Fused r s (.join x y)
  | lam {n} {r s : Fin n} {b} : Fused r.succ s.succ b → Fused r s (.lam b)
  | kon {n} {r s : Fin n} {b} : Fused r s b → Fused r s (.kon b)
  | cancel {n} {r s : Fin n} {b} : Fused r s b →
      Fused r s (.app (.var r) (.app (.var s) b))

/-- A total, computable recognizer for the sufficient grammar. -/
def check {n : Nat} (r s : Fin n) : LambdaKappa n → Bool
  | .var i => !(i == r) && !(i == s)
  | .bot | .top => true
  | .app f x => (check r s f && check r s x) ||
      match f, x with
      | .var i, .app (.var j) y => i == r && j == s && check r s y
      | _, _ => false
  | .join x y => check r s x && check r s y
  | .lam b => check r.succ s.succ b
  | .kon b => check r s b

theorem check_app {n : Nat} (r s : Fin n) (f x : LambdaKappa n) :
    check r s (.app f x) = ((check r s f && check r s x) ||
      match f, x with
      | .var i, .app (.var j) y => i == r && j == s && check r s y
      | _, _ => false) := by
  conv_lhs => unfold check

theorem check_sound {n : Nat} (r s : Fin n) (t : LambdaKappa n) (h : check r s t = true) :
    Fused r s t := by
  cases t with
  | var i =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact .var h.1 h.2
  | bot => exact .bot
  | top => exact .top
  | app f x =>
    rw [check_app] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨hf, hx⟩ := Bool.and_eq_true_iff.mp h
      exact .app (check_sound r s f hf) (check_sound r s x hx)
    · split at h
      next =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hy⟩ := h
        exact .cancel (check_sound _ _ _ hy)
      next => cases h
  | join x y =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    exact .join (check_sound r s x hx) (check_sound r s y hy)
  | lam b => exact .lam (check_sound r.succ s.succ b h)
  | kon b => exact .kon (check_sound r s b h)
termination_by sizeOf t

theorem Fused.check_eq_true {n : Nat} {r s : Fin n} {t : LambdaKappa n}
    (h : Fused r s t) : check r s t = true := by
  induction h with
  | var hr hs => simp [check, hr, hs]
  | bot => rfl
  | top => rfl
  | app hf hx ihf ihx =>
    rw [check_app]
    exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨ihf, ihx⟩))
  | join hx hy ihx ihy => simp only [check, ihx, ihy, Bool.true_and]
  | lam hb ih => exact ih
  | kon hb ih => exact ih
  | cancel hb ih => simp [check, ih]

theorem check_iff {n : Nat} (r s : Fin n) (t : LambdaKappa n) :
    check r s t = true ↔ Fused r s t := ⟨check_sound r s t, Fused.check_eq_true⟩

theorem Fused.rename {n : Nat} {r s : Fin n} {t : LambdaKappa n} (ht : Fused r s t)
    {m : Nat} (ρ : Fin n → Fin m) (hρ : Function.Injective ρ) :
    Fused (ρ r) (ρ s) (t.rename ρ) := by
  induction ht generalizing m with
  | var hr hs => exact .var (fun h => hr (hρ h)) (fun h => hs (hρ h))
  | bot => exact .bot
  | top => exact .top
  | app hf hx ihf ihx => exact .app (ihf ρ hρ) (ihx ρ hρ)
  | join hx hy ihx ihy => exact .join (ihx ρ hρ) (ihy ρ hρ)
  | kon hb ih => exact .kon (ih ρ hρ)
  | cancel hb ih => exact .cancel (ih ρ hρ)
  | lam hb ih =>
    apply Fused.lam
    apply ih (LambdaKappa.liftRen ρ)
    intro a b h
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b => cases h
    | succ a =>
      cases b using Fin.cases with
      | zero => cases h
      | succ b => exact congrArg Fin.succ (hρ (Fin.succ_inj.mp h))

/-- Substitution may copy any certified argument, retaining all sandwiches. -/
theorem Fused.subst {n : Nat} {r s : Fin n} {t : LambdaKappa n} (ht : Fused r s t)
    {m : Nat} {r' s' : Fin m} (σ : Fin n → LambdaKappa m)
    (hr : σ r = .var r') (hs : σ s = .var s')
    (hσ : ∀ i, i ≠ r → i ≠ s → Fused r' s' (σ i)) :
    Fused r' s' (t.subst σ) := by
  induction ht generalizing m with
  | var hi hj => exact hσ _ hi hj
  | bot => exact .bot
  | top => exact .top
  | app hf hx ihf ihx => exact .app (ihf σ hr hs hσ) (ihx σ hr hs hσ)
  | join hx hy ihx ihy => exact .join (ihx σ hr hs hσ) (ihy σ hr hs hσ)
  | kon hb ih => exact .kon (ih σ hr hs hσ)
  | cancel hb ih =>
    simp only [LambdaKappa.subst, hr, hs]
    exact .cancel (ih σ hr hs hσ)
  | lam hb ih =>
    apply Fused.lam
    apply ih (LambdaKappa.liftSub σ)
    · simp only [LambdaKappa.liftSub, Fin.cases_succ, hr, LambdaKappa.rename]
    · simp only [LambdaKappa.liftSub, Fin.cases_succ, hs, LambdaKappa.rename]
    · intro i hir his
      cases i using Fin.cases with
      | zero => exact .var (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _))
      | succ i =>
        exact (hσ i (fun h => hir (congrArg Fin.succ h))
          (fun h => his (congrArg Fin.succ h))).rename Fin.succ (Fin.succ_injective _)

inductive BetaStep : {n : Nat} → LambdaKappa n → LambdaKappa n → Prop where
  | beta {n} (b : LambdaKappa (n + 1)) (x : LambdaKappa n) :
      BetaStep (.app (.lam b) x) (b.substZero x)
  | appLeft {n} {f g : LambdaKappa n} (x) : BetaStep f g → BetaStep (.app f x) (.app g x)
  | appRight {n} {x y : LambdaKappa n} (f) : BetaStep x y → BetaStep (.app f x) (.app f y)
  | joinLeft {n} {x y : LambdaKappa n} (z) : BetaStep x y → BetaStep (.join x z) (.join y z)
  | joinRight {n} {x y : LambdaKappa n} (z) : BetaStep x y → BetaStep (.join z x) (.join z y)
  | lam {n} {a b : LambdaKappa (n + 1)} : BetaStep a b → BetaStep (.lam a) (.lam b)
  | kon {n} {a b : LambdaKappa n} : BetaStep a b → BetaStep (.kon a) (.kon b)

theorem BetaStep.denote_eq {n : Nat} {a b : LambdaKappa n} (h : BetaStep a b)
    (env : Fin n → Behavior) : a.denote env = b.denote env := by
  induction h with
  | beta b x => exact LambdaKappa.denote_beta env b x
  | appLeft x h ih => exact congrArg (fun f => Observation.Behavior.app f (x.denote env)) (ih env)
  | appRight f h ih => exact congrArg (Observation.Behavior.app (f.denote env)) (ih env)
  | joinLeft z h ih =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join, ih env]
  | joinRight z h ih =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join, ih env]
  | lam h ih =>
    apply ext
    intro x
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, ih]
  | kon h ih =>
    apply ext
    intro x
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply, ih]

/-- The literal grammar survives every beta step, including copying. -/
theorem BetaStep.preserves_fused {n : Nat} {a b : LambdaKappa n} (h : BetaStep a b) :
    ∀ r s, Fused r s a → Fused r s b := by
  intro r s ht
  induction ht with
  | var => cases h
  | bot => cases h
  | top => cases h
  | @app n r s f x hf hx ihf ihx =>
    cases h with
    | beta body _ =>
      cases hf with
      | lam hb =>
        apply hb.subst (Fin.cases x LambdaKappa.var) rfl rfl
        intro i hir his
        cases i using Fin.cases with
        | zero => exact hx
        | succ i =>
          exact .var (fun h => hir (congrArg Fin.succ h))
            (fun h => his (congrArg Fin.succ h))
    | appLeft _ h => exact .app (ihf h) hx
    | appRight _ h => exact .app hf (ihx h)
  | cancel hb ih =>
    cases h with
    | appLeft _ h => cases h
    | appRight _ h =>
      cases h with
      | appLeft _ h => cases h
      | appRight _ h => exact .cancel (ih h)
  | join hx hy ihx ihy =>
    cases h with
    | joinLeft _ h => exact .join (ihx h) hy
    | joinRight _ h => exact .join hx (ihy h)
  | lam hb ih =>
    cases h with
    | lam h => exact .lam (ih h)
  | kon hb ih =>
    cases h with
    | kon h => exact .kon (ih h)

/-- The denotation depends on the distinguished variables only through
their composite, which is exactly the premise of semantic A fusion. -/
theorem Fused.factor {n : Nat} {r s : Fin n} {t : LambdaKappa n} (ht : Fused r s t)
    (env env' : Fin n → Behavior)
    (he : ∀ i, i ≠ r → i ≠ s → env i = env' i)
    (hc : Algebra.comp (env r) (env s) = Algebra.comp (env' r) (env' s)) :
    t.denote env = t.denote env' := by
  induction ht with
  | var hr hs => exact he _ hr hs
  | bot => rfl
  | top => rfl
  | app hf hx ihf ihx => exact congrArg₂ Observation.Behavior.app (ihf env env' he hc) (ihx env env' he hc)
  | join hx hy ihx ihy =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join,
      ihx env env' he hc, ihy env env' he hc]
  | kon hb ih =>
    apply ext
    intro x
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply, ih env env' he hc]
  | @cancel n r s b hb ih =>
    change Observation.Behavior.app (env r) (Observation.Behavior.app (env s) (LambdaKappa.denote env _)) =
      Observation.Behavior.app (env' r) (Observation.Behavior.app (env' s) (LambdaKappa.denote env' _))
    rw [← Observation.Behavior.comp_apply, ← Observation.Behavior.comp_apply,
      hc, ih env env' he hc]
  | lam hb ih =>
    apply ext
    intro x
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    apply ih
    · intro i hir his
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        exact he i (fun h => hir (congrArg Fin.succ h)) (fun h => his (congrArg Fin.succ h))
    · exact hc

/-- Compile the original two-variable body, with R at index 1 and S at 0. -/
def bodyTerm (t : LambdaKappa 2) : Term := t.toExpr.bindFin.bindFin.closeFin

/-- Replace R by a fresh composite parameter and S by I, then abstract
that parameter. This is finite syntax and has no free R or S. -/
def functionTerm (t : LambdaKappa 2) : Term :=
  let σ : Fin 2 → Expr (Fin 1) := Fin.cases (.const .identity) (Fin.cases (.var 0) Fin.elim0)
  (Polynomial.substExpr σ t.toExpr).bindFin.closeFin

theorem bodyTerm_apply (t : LambdaKappa 2) (r s : Behavior) :
    Observation.Behavior.app (Observation.Behavior.app (Algebra.denote (bodyTerm t)) r) s =
      t.denote (Fin.cases s (Fin.cases r Fin.elim0)) := by
  simp only [bodyTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply]
  rfl

theorem functionTerm_apply (t : LambdaKappa 2) (q : Behavior) :
    Observation.Behavior.app (Algebra.denote (functionTerm t)) q =
      t.denote (Fin.cases (Algebra.denote .identity) (Fin.cases q Fin.elim0)) := by
  simp only [functionTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Polynomial.eval_substExpr]
  change Algebra.eval _ t.toExpr = Algebra.eval _ t.toExpr
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

/-- The syntactic certificate discharges the existing semantic fusion
premise, with an explicit finite function independent of R and S. -/
theorem Fused.aBind_fusion {t : LambdaKappa 2} (ht : Fused 1 0 t) :
    Observation.Behavior.app aConstructor (Algebra.denote (bodyTerm t)) =
      Observation.Behavior.app (Algebra.denote (functionTerm t)) (Algebra.denote .identity) := by
  apply Observation.Behavior.aBind_fusion
  intro r s
  rw [bodyTerm_apply, functionTerm_apply]
  apply ht.factor
  · intro i hir his
    cases i using Fin.cases with
    | zero => exact False.elim (his rfl)
    | succ i =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact False.elim (hir rfl)
  · change Algebra.comp r s = Algebra.comp (Algebra.comp r s) (Algebra.denote .identity)
    exact (Algebra.comp_identity _).symm

end Hstar.AFusionSyntax
