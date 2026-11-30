module

public import Hstar.TypedCallbacks
public import Hstar.TypeClosure
public import Hstar.A.Definable
import Hstar.A.Applications

/-!
# Raw A casts for hereditary arrow codes

The atom of a ProbeType Unit denotes the one bound type variable. Arrows
reverse its retraction/section pair in the domain. Every code has a finite
generator, and its raw A cast is extensive. A logical relation proves that
every finite simply typed lambda-join term is fixed by this cast, with joins
allowed at every node. This soundness theorem alone is not idempotence on
arbitrary inputs; observation coverage of raw outputs is a separate premise.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

abbrev TypeCode := ProbeType Unit

def action (t : TypeCode) (r s : Behavior) : PairData := probePair (fun _ => (r, s)) t

def actionExpr : TypeCode → Expr (Fin 2) × Expr (Fin 2)
  | .atom _ => (.var 1, .var 0)
  | .arrow a b =>
    let pa := actionExpr a
    let pb := actionExpr b
    (.app (.app (.const .typeArrow) pa.2) pb.1,
     .app (.app (.const .typeArrow) pa.1) pb.2)

def generator (t : TypeCode) : Term := Expr.closeFin (actionExpr t).1.bindFin.bindFin

def rawTerm (t : TypeCode) : Term := .app .aConstructor (generator t)

def raw (t : TypeCode) : Behavior := Algebra.denote (rawTerm t)

theorem action_retract_apply (a b : TypeCode) (r s f x : Behavior) :
    app (app (action (.arrow a b) r s).1 f) x =
      app (action b r s).1 (app f (app (action a r s).2 x)) :=
  probe_retract_at (fun _ => (r, s)) a b f x

theorem action_section_apply (a b : TypeCode) (r s f x : Behavior) :
    app (app (action (.arrow a b) r s).2 f) x =
      app (action b r s).2 (app f (app (action a r s).1 x)) :=
  probe_section_at (fun _ => (r, s)) a b f x

theorem eval_actionExpr (t : TypeCode) (r s : Behavior) :
    Algebra.eval (pairEnv r s) (actionExpr t).1 = (action t r s).1 ∧
    Algebra.eval (pairEnv r s) (actionExpr t).2 = (action t r s).2 := by
  induction t with
  | atom _ => exact ⟨rfl, rfl⟩
  | arrow a b ha hb =>
    simp only [actionExpr, Algebra.eval, ha.1, ha.2, hb.1, hb.2]
    constructor
    · apply ext
      intro f
      apply ext
      intro x
      change app (app (TypeConstruction.arrow (action a r s).2 (action b r s).1) f) x = _
      rw [TypeConstruction.arrow_apply]
      exact (probe_retract_at (fun _ => (r, s)) a b f x).symm
    · apply ext
      intro f
      apply ext
      intro x
      change app (app (TypeConstruction.arrow (action a r s).1 (action b r s).2) f) x = _
      rw [TypeConstruction.arrow_apply]
      exact (probe_section_at (fun _ => (r, s)) a b f x).symm

theorem generator_apply (t : TypeCode) (r s : Behavior) :
    app (app (Algebra.denote (generator t)) r) s = (action t r s).1 := by
  simp only [generator, Expr.denote_closeFin, Expr.eval_bindFin_apply]
  exact (eval_actionExpr t r s).1

theorem action_admissible (t : TypeCode) {r s : Behavior} (h : Algebra.Admissible r s) :
    Algebra.Admissible (action t r s).1 (action t r s).2 := by
  induction t with
  | atom _ => exact h
  | arrow a b ha hb =>
    exact Algebra.admissible_comp (Algebra.admissible_post hb) (Algebra.admissible_pre ha)

theorem action_identity (t : TypeCode) :
    action t (Algebra.denote .identity) (Algebra.denote .identity) =
      (Algebra.denote .identity, Algebra.denote .identity) := by
  induction t with
  | atom _ => rfl
  | arrow a b ha hb =>
    apply Prod.ext
    · apply ext
      intro f
      apply ext
      intro x
      rw [action_retract_apply]
      rw [ha, hb, Observation.Behavior.identity_apply, Observation.Behavior.identity_apply,
        Observation.Behavior.identity_apply]
    · apply ext
      intro f
      apply ext
      intro x
      rw [action_section_apply]
      rw [ha, hb, Observation.Behavior.identity_apply, Observation.Behavior.identity_apply,
        Observation.Behavior.identity_apply]

theorem raw_head_le_iff (t : TypeCode) (f z : Behavior) (xs : List Behavior) :
    applyList (app (raw t) f) xs ≤ z ↔ ∀ r s, Algebra.Admissible r s →
      applyList (app (action t r s).1 f) xs ≤ z := by
  change applyList (app (app aConstructor (Algebra.denote (generator t))) f) xs ≤ z ↔ _
  have h := aConstructor_head_le_iff (Algebra.denote (generator t)) (f :: xs) z
  simpa only [applyList, generator_apply] using h

theorem raw_extensive (t : TypeCode) (f : Behavior) : f ≤ app (raw t) f := by
  have h := (raw_head_le_iff t f (app (raw t) f) []).mp le_rfl
    (Algebra.denote .identity) (Algebra.denote .identity) Algebra.admissible_identity
  change app (action t _ _).1 f ≤ _ at h
  simpa only [action_identity, Observation.Behavior.identity_apply] using h

theorem transport_le_raw (t : TypeCode) {r s : Behavior} (h : Algebra.Admissible r s)
    (f : Behavior) : app (action t r s).1 f ≤ app (raw t) f :=
  (raw_head_le_iff t f (app (raw t) f) []).mp le_rfl r s h

theorem probePair_comp {α : Type} (t : ProbeType α) (ρ σ : α → PairData) :
    probePair (fun i => composePair (ρ i) (σ i)) t =
      composePair (probePair ρ t) (probePair σ t) := by
  let η := fun i => composePair (ρ i) (σ i)
  change probePair η t = _
  induction t with
  | atom _ => rfl
  | arrow a b ha hb =>
    apply Prod.ext
    · apply ext
      intro f
      apply ext
      intro x
      change app (app (probePair η (.arrow a b)).1 f) x =
        app (app (Algebra.comp (probePair ρ (.arrow a b)).1 (probePair σ (.arrow a b)).1) f) x
      rw [Behavior.comp_apply, probe_retract_at, probe_retract_at, probe_retract_at, ha, hb]
      simp only [composePair, Behavior.comp_apply]
    · apply ext
      intro f
      apply ext
      intro x
      change app (app (probePair η (.arrow a b)).2 f) x =
        app (app (Algebra.comp (probePair σ (.arrow a b)).2 (probePair ρ (.arrow a b)).2) f) x
      rw [Behavior.comp_apply, probe_section_at, probe_section_at, probe_section_at, ha, hb]
      simp only [composePair, Behavior.comp_apply]

theorem action_comp (t : TypeCode) (r s u v : Behavior) :
    action t (Algebra.comp r u) (Algebra.comp v s) =
      composePair (action t r s) (action t u v) :=
  probePair_comp t (fun _ => (r, s)) (fun _ => (u, v))

/-- At the atom, left values lie below the section's image, with top as an
explicit error alternative. This relation is closed under finite joins. -/
def RelWith {α : Type} (sec : α → Behavior) : ProbeType α → Behavior → Behavior → Prop
  | .atom i, x, y => x ≤ app (sec i) y ∨ y = ⊤
  | .arrow a b, f, g => ∀ x y, RelWith sec a x y → RelWith sec b (app f x) (app g y)

theorem RelWith.mono {α : Type} {sec : α → Behavior} {t : ProbeType α} {x y x' y' : Behavior}
    (h : RelWith sec t x y) (hx : x' ≤ x) (hy : y ≤ y') : RelWith sec t x' y' := by
  induction t generalizing x y x' y' with
  | atom _ =>
    rcases h with h | h
    · exact Or.inl (hx.trans (h.trans (app_mono le_rfl hy)))
    · exact Or.inr (_root_.le_top.antisymm (h ▸ hy))
  | arrow a b _ hb =>
    intro u v huv
    exact hb (h u v huv) (app_mono hx le_rfl) (app_mono hy le_rfl)

theorem RelWith.bot {α : Type} (sec : α → Behavior) (t : ProbeType α) (y : Behavior) : RelWith sec t ⊥ y := by
  induction t generalizing y with
  | atom _ => exact Or.inl _root_.bot_le
  | arrow a b _ hb =>
    intro u v _
    rw [bot_apply]
    exact hb _

theorem RelWith.top {α : Type} (sec : α → Behavior) (t : ProbeType α) (x : Behavior) : RelWith sec t x ⊤ := by
  induction t generalizing x with
  | atom _ => exact Or.inr rfl
  | arrow a b _ hb =>
    intro u v _
    rw [top_apply]
    exact hb _

theorem RelWith.join {α : Type} {sec : α → Behavior} {t : ProbeType α} {x y u v : Behavior}
    (h : RelWith sec t x u) (h' : RelWith sec t y v) : RelWith sec t (x ⊔ y) (u ⊔ v) := by
  induction t generalizing x y u v with
  | atom _ =>
    rcases h with h | h
    · rcases h' with h' | h'
      · exact Or.inl (sup_le (h.trans (app_mono le_rfl le_sup_left))
          (h'.trans (app_mono le_rfl le_sup_right)))
      · exact Or.inr (by rw [h', sup_top_eq])
    · exact Or.inr (by rw [h, top_sup_eq])
  | arrow a b _ hb =>
    intro z w hzw
    rw [sup_app, sup_app]
    exact hb (h z w hzw) (h' z w hzw)

theorem rel_probePair {α : Type} (t : ProbeType α) (ρ : α → PairData)
    (hadm : ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) :
    (∀ x y, RelWith (fun i => (ρ i).2) t x y → app (probePair ρ t).1 x ≤ y) ∧
      (∀ y, RelWith (fun i => (ρ i).2) t (app (probePair ρ t).2 y) y) := by
  induction t with
  | atom i =>
    constructor
    · intro x y h
      rcases h with h | h
      · exact (app_mono le_rfl h).trans ((Algebra.admissible_iff _ _).mp (hadm i) y)
      · rw [h]; exact _root_.le_top
    · intro y; exact Or.inl le_rfl
  | arrow a b ha hb =>
    constructor
    · intro f g h
      apply Algebra.le_of_app_le
      intro x
      change app (app (probePair ρ (.arrow a b)).1 f) x ≤ app g x
      rw [probe_retract_at]
      exact hb.1 _ _ (h _ _ (ha.2 x))
    · intro f x y hxy
      rw [probe_section_at]
      exact (hb.2 (app f (app (probePair ρ a).1 x))).mono le_rfl
        (app_mono le_rfl (ha.1 x y hxy))

theorem fundamentalWith {α : Type} {n : Nat} {Γ : Fin n → ProbeType α}
    {t : LambdaKappa n} {a : ProbeType α} (ht : t.HasType Γ a) (sec : α → Behavior) (env env' : Fin n → Behavior)
    (he : ∀ i, RelWith sec (Γ i) (env i) (env' i)) : RelWith sec a (t.denote env) (t.denote env') := by
  induction ht with
  | var Γ v => exact he v
  | bot Γ a =>
    change RelWith sec a (Algebra.denote .bottom) _
    rw [denote_bottom]
    exact RelWith.bot sec a _
  | top Γ a =>
    change RelWith sec a _ (Algebra.denote .top)
    rw [denote_top]
    exact RelWith.top sec a _
  | app hf hx ihf ihx => exact (ihf env env' he) _ _ (ihx env env' he)
  | join hx hy ihx ihy =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join]
    exact (ihx env env' he).join (ihy env env' he)
  | lam hb ih =>
    intro x y hxy
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    exact ih (Fin.cases x env) (Fin.cases y env') (fun i => Fin.cases hxy (fun j => he j) i)
  | kon hb ih =>
    intro x y _
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact ih env env' he

abbrev Rel (sec : Behavior) : TypeCode → Behavior → Behavior → Prop :=
  RelWith (fun _ => sec)

theorem Rel.mono {sec : Behavior} {t : TypeCode} {x y x' y' : Behavior}
    (h : Rel sec t x y) (hx : x' ≤ x) (hy : y ≤ y') : Rel sec t x' y' :=
  RelWith.mono h hx hy

theorem Rel.bot (sec : Behavior) (t : TypeCode) (y : Behavior) : Rel sec t ⊥ y :=
  RelWith.bot _ t y

theorem Rel.top (sec : Behavior) (t : TypeCode) (x : Behavior) : Rel sec t x ⊤ :=
  RelWith.top _ t x

theorem Rel.join {sec : Behavior} {t : TypeCode} {x y u v : Behavior}
    (h : Rel sec t x u) (h' : Rel sec t y v) : Rel sec t (x ⊔ y) (u ⊔ v) :=
  RelWith.join h h'

theorem rel_action (t : TypeCode) {r s : Behavior} (hadm : Algebra.Admissible r s) :
    (∀ x y, Rel s t x y → app (action t r s).1 x ≤ y) ∧
      (∀ y, Rel s t (app (action t r s).2 y) y) :=
  rel_probePair t (fun _ => (r, s)) (fun _ => hadm)

theorem fundamental {n : Nat} {Γ : Fin n → TypeCode} {t : LambdaKappa n} {a : TypeCode}
    (ht : t.HasType Γ a) (sec : Behavior) (env env' : Fin n → Behavior)
    (he : ∀ i, Rel sec (Γ i) (env i) (env' i)) : Rel sec a (t.denote env) (t.denote env') :=
  fundamentalWith ht (fun _ => sec) env env' he

/-- Soundness for all hereditary arrow types and all finite typed terms,
including nondeterministic joins at arbitrary depths. -/
theorem raw_fixes_typed {t : LambdaKappa 0} {a : TypeCode}
    (ht : t.HasType Fin.elim0 a) : app (raw a) (t.denote Fin.elim0) = t.denote Fin.elim0 := by
  apply le_antisymm ?_ (raw_extensive a _)
  apply (raw_head_le_iff a _ _ []).mpr
  intro r s hadm
  exact (rel_action a hadm).1 _ _
    (fundamental ht s Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))

end Hstar.Hereditary
