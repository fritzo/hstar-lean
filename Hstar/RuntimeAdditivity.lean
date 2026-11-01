module

public import Hstar.LambdaSubstitution
public import Hstar.PairJoinObstruction
public import Hstar.BohmStrictCallbacks

/-!
# A sufficient syntactic condition for additive runtime contexts

One occurrence in source syntax does not prevent beta reduction from
duplicating the substituted value. `headAdditive` instead permits the hole
only through function positions, joins, and abstraction. Application
arguments must not contain the hole.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)

def avoids {n : Nat} (hole : Fin n) : LambdaKappa n → Bool
  | .var v => decide (v ≠ hole)
  | .bot | .top => true
  | .app f x | .join f x => f.avoids hole && x.avoids hole
  | .lam b => b.avoids hole.succ
  | .kon b => b.avoids hole

theorem denote_eq_of_avoids {n : Nat} (t : LambdaKappa n) (hole : Fin n)
    (h : t.avoids hole = true) (env env' : Fin n → Behavior)
    (he : ∀ j, j ≠ hole → env j = env' j) : t.denote env = t.denote env' := by
  induction t with
  | var v => exact he v (of_decide_eq_true h)
  | bot | top => rfl
  | app f x hf hx =>
    obtain ⟨hfa, hxa⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ Observation.Behavior.app (hf hole hfa env env' he) (hx hole hxa env env' he)
  | join a b ha hb =>
    obtain ⟨haa, hba⟩ := Bool.and_eq_true_iff.mp h
    rw [denote_join, denote_join, ha hole haa env env' he, hb hole hba env env' he]
  | lam b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, denote_lam_apply]
    apply ih hole.succ h (Fin.cases x env) (Fin.cases x env')
    intro j
    exact Fin.cases (fun _ => rfl) (fun k hk => he k (by simpa using hk)) j
  | kon b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_kon_apply, denote_kon_apply]
    exact ih hole h env env' he

def headAdditive {n : Nat} (hole : Fin n) : LambdaKappa n → Bool
  | .var _ | .bot | .top => true
  | .app f x => f.headAdditive hole && x.avoids hole
  | .join a b => a.headAdditive hole && b.headAdditive hole
  | .lam b => b.headAdditive hole.succ
  | .kon b => b.headAdditive hole

/-- Equality of behaviors, with no normalization assumption on the source
or on the values assigned to its free variables. -/
theorem denote_sup_of_headAdditive {n : Nat} (t : LambdaKappa n) (hole : Fin n)
    (h : t.headAdditive hole = true) (env env' : Fin n → Behavior)
    (he : ∀ j, j ≠ hole → env j = env' j) :
    t.denote (fun j => env j ⊔ env' j) = t.denote env ⊔ t.denote env' := by
  induction t with
  | var => rfl
  | bot | top => exact (sup_idem _).symm
  | app f x hf _ =>
    obtain ⟨hfa, hxa⟩ := Bool.and_eq_true_iff.mp h
    have hxx := x.denote_eq_of_avoids hole hxa env env' he
    have hx := x.denote_eq_of_avoids hole hxa (fun j => env j ⊔ env' j) env
      (fun j hj => by rw [← he j hj, sup_idem])
    change Observation.Behavior.app (f.denote _) (x.denote _) = _
    rw [hf hole hfa env env' he, hx, Observation.Behavior.sup_app]
    change _ = Observation.Behavior.app (f.denote env) (x.denote env) ⊔
      Observation.Behavior.app (f.denote env') (x.denote env')
    rw [hxx]
  | join a b ha hb =>
    obtain ⟨haa, hba⟩ := Bool.and_eq_true_iff.mp h
    rw [denote_join, denote_join, denote_join, ha hole haa env env' he,
      hb hole hba env env' he]
    exact sup_sup_sup_comm _ _ _ _
  | lam b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, Observation.Behavior.sup_app, denote_lam_apply, denote_lam_apply]
    have hlift : (fun j => Fin.cases x env j ⊔ Fin.cases x env' j) =
        Fin.cases x (fun j => env j ⊔ env' j) := by
      funext j
      exact Fin.cases (sup_idem _) (fun _ => rfl) j
    rw [← hlift]
    apply ih hole.succ h (Fin.cases x env) (Fin.cases x env')
    intro j
    exact Fin.cases (fun _ => rfl) (fun k hk => he k (by simpa using hk)) j
  | kon b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_kon_apply, Observation.Behavior.sup_app, denote_kon_apply, denote_kon_apply]
    exact ih hole h env env' he

def fill (t : LambdaKappa 1) (x : Behavior) : Behavior :=
  t.denote (Fin.cases x Fin.elim0)

theorem fill_sup_of_headAdditive (t : LambdaKappa 1) (h : t.headAdditive 0 = true)
    (a b : Behavior) : t.fill (a ⊔ b) = t.fill a ⊔ t.fill b := by
  let ea : Fin 1 → Behavior := Fin.cases a Fin.elim0
  let eb : Fin 1 → Behavior := Fin.cases b Fin.elim0
  have he : ∀ j : Fin 1, j ≠ 0 →
      ea j = eb j := by
    intro j hj
    exact False.elim (hj (Fin.ext (by omega)))
  have hj : (fun j => ea j ⊔ eb j) = (Fin.cases (a ⊔ b) Fin.elim0 : Fin 1 → Behavior) := by
    funext j
    have hz : j = 0 := Fin.ext (by omega)
    subst j
    rfl
  have hh := t.denote_sup_of_headAdditive 0 h ea eb he
  rw [hj] at hh
  exact hh

/-- Count all occurrences, a stronger restriction than one occurrence per path. -/
def occurrences {n : Nat} (hole : Fin n) : LambdaKappa n → Nat
  | .var v => if v = hole then 1 else 0
  | .bot | .top => 0
  | .app f x | .join f x => f.occurrences hole + x.occurrences hole
  | .lam b => b.occurrences hole.succ
  | .kon b => b.occurrences hole

/-- No join or TOP node occurs in the source skeleton. -/
def skeleton {n : Nat} : LambdaKappa n → Bool
  | .var _ | .bot => true
  | .top | .join _ _ => false
  | .app f x => f.skeleton && x.skeleton
  | .lam b | .kon b => b.skeleton

/-- `(λx. x x) v` contains the hole once, but beta reduction duplicates it. -/
def selfAppSkeleton : LambdaKappa 1 := .app (.lam (.app (.var 0) (.var 0))) (.var 0)

theorem selfAppSkeleton_fill (x : Behavior) :
    selfAppSkeleton.fill x = Observation.Behavior.app x x := by
  change Observation.Behavior.app
    ((.lam (.app (.var 0) (.var 0)) : LambdaKappa 1).denote (Fin.cases x Fin.elim0)) x = _
  rw [denote_lam_apply]
  rfl

theorem selfAppSkeleton_counterexample :
    selfAppSkeleton.skeleton = true ∧ selfAppSkeleton.occurrences 0 = 1 ∧
      selfAppSkeleton.fill ⊥ = ⊥ ∧
      selfAppSkeleton.fill (Observation.Behavior.crossProbeLeft ⊔
        Observation.Behavior.crossProbeRight) ≠
      selfAppSkeleton.fill Observation.Behavior.crossProbeLeft ⊔
        selfAppSkeleton.fill Observation.Behavior.crossProbeRight := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [selfAppSkeleton_fill, Observation.Behavior.bot_apply]
  · rw [selfAppSkeleton_fill, selfAppSkeleton_fill, selfAppSkeleton_fill,
      Observation.Behavior.crossProbeLeft_self, Observation.Behavior.crossProbeRight_self, sup_idem]
    exact Observation.Behavior.selfApply_join_ne_bot ∘
      (fun h => (Observation.Behavior.selfApply_apply _).trans h)

/-- A finite normal example also refutes path-linearity alone, without
depending on a pending beta step. This example is not strict. -/
def normalArgumentContext : Bohm 1 := .lam (.head 0 (.cons (.head 1 .nil) .nil))

theorem normalArgumentContext_apply (x f : Behavior) :
    Observation.Behavior.app (normalArgumentContext.fill x) f = Observation.Behavior.app f x := by
  rw [Bohm.fill, normalArgumentContext, Bohm.denote_lam_apply, Bohm.denote_head_values]
  rfl

theorem normalArgumentContext_counterexample :
    normalArgumentContext.topFree = true ∧ normalArgumentContext.holeLinear 0 = true ∧
      normalArgumentContext.fill (Observation.Behavior.crossProbeLeft ⊔
        Observation.Behavior.crossProbeRight) ≠
      normalArgumentContext.fill Observation.Behavior.crossProbeLeft ⊔
        normalArgumentContext.fill Observation.Behavior.crossProbeRight := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hh := congrArg (fun f => Observation.Behavior.app f Observation.Behavior.selfApply) h
  rw [normalArgumentContext_apply, Observation.Behavior.sup_app, normalArgumentContext_apply,
    normalArgumentContext_apply] at hh
  have hl : Observation.Behavior.app Observation.Behavior.selfApply
      Observation.Behavior.crossProbeLeft = ⊥ := by
    rw [Observation.Behavior.selfApply_apply, Observation.Behavior.crossProbeLeft_self]
  have hr : Observation.Behavior.app Observation.Behavior.selfApply
      Observation.Behavior.crossProbeRight = ⊥ := by
    rw [Observation.Behavior.selfApply_apply, Observation.Behavior.crossProbeRight_self]
  rw [hl, hr, sup_idem] at hh
  exact Observation.Behavior.selfApply_join_ne_bot hh

end Hstar.LambdaKappa
