module

public import Hstar.TypedCallbacks
import Hstar.HereditaryCasts
public import Hstar.TypeClosure
import Hstar.AClosureCriteria

/-! Prenex casts with any finite number of independently quantified atoms. -/

public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-- The two fields of each pair occupy adjacent slots, with the innermost
pair at slots 0 and 1. -/
private def pairVars {n : Nat} (i : Fin n) : Expr (Fin (0 + 2 * n)) × Expr (Fin (0 + 2 * n)) :=
  (.var ⟨2 * i.val + 1, by omega⟩, .var ⟨2 * i.val, by omega⟩)

private def prenexAction {n : Nat} : ProbeType (Fin n) → Expr (Fin (0 + 2 * n)) × Expr (Fin (0 + 2 * n))
  | .atom i => pairVars i
  | .arrow a b =>
    let pa := prenexAction a
    let pb := prenexAction b
    (.app (.app (.const .typeArrow) pa.2) pb.1,
     .app (.app (.const .typeArrow) pa.1) pb.2)

private def bindPairs {m : Nat} : (n : Nat) → Expr (Fin (m + 2 * n)) → Expr (Fin m)
  | 0, body => body
  | n + 1, body => bindPairs n (.app (.const .aConstructor) body.bindFin.bindFin)

def prenexRawTerm {n : Nat} (t : ProbeType (Fin n)) : Term :=
  Expr.closeFin (bindPairs n (prenexAction t).1)

def prenexRaw {n : Nat} (t : ProbeType (Fin n)) : Behavior := Algebra.denote (prenexRawTerm t)

private def packPairs {m : Nat} (env : Fin m → Behavior) :
    (n : Nat) → (Fin n → PairData) → Fin (m + 2 * n) → Behavior
  | 0, _ => env
  | n + 1, ρ => Fin.cases (ρ 0).2 (Fin.cases (ρ 0).1 (packPairs env n (fun i => ρ i.succ)))

private theorem eval_pairVars {n : Nat} (ρ : Fin n → PairData) (i : Fin n) :
    Algebra.eval (packPairs Fin.elim0 n ρ) (pairVars i).1 = (ρ i).1 ∧
      Algebra.eval (packPairs Fin.elim0 n ρ) (pairVars i).2 = (ρ i).2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨rfl, rfl⟩
    · have h := ih (fun j => ρ j.succ) j
      constructor
      · change packPairs Fin.elim0 (n + 1) ρ ⟨2 * j.succ.val + 1, by omega⟩ = _
        have he : 2 * j.succ.val + 1 = (2 * j.val + 1) + 2 := by simp only [Fin.val_succ]; omega
        rw [show (⟨2 * j.succ.val + 1, by omega⟩ : Fin (0 + 2 * (n + 1))) =
          (⟨2 * j.val + 1, by omega⟩ : Fin (0 + 2 * n)).succ.succ from Fin.ext he]
        exact h.1
      · change packPairs Fin.elim0 (n + 1) ρ ⟨2 * j.succ.val, by omega⟩ = _
        have he : 2 * j.succ.val = (2 * j.val) + 2 := by simp only [Fin.val_succ]; omega
        rw [show (⟨2 * j.succ.val, by omega⟩ : Fin (0 + 2 * (n + 1))) =
          (⟨2 * j.val, by omega⟩ : Fin (0 + 2 * n)).succ.succ from Fin.ext he]
        exact h.2

private theorem eval_prenexAction {n : Nat} (ρ : Fin n → PairData) (t : ProbeType (Fin n)) :
    Algebra.eval (packPairs Fin.elim0 n ρ) (prenexAction t).1 = (probePair ρ t).1 ∧
      Algebra.eval (packPairs Fin.elim0 n ρ) (prenexAction t).2 = (probePair ρ t).2 := by
  induction t with
  | atom i => exact eval_pairVars ρ i
  | arrow a b ha hb =>
    simp only [prenexAction, Algebra.eval, ha.1, ha.2, hb.1, hb.2]
    constructor <;> apply ext <;> intro f <;> apply ext <;> intro x
    · change app (app (TypeConstruction.arrow (probePair ρ a).2 (probePair ρ b).1) f) x = _
      rw [TypeConstruction.arrow_apply, probe_retract_at]
    · change app (app (TypeConstruction.arrow (probePair ρ a).1 (probePair ρ b).2) f) x = _
      rw [TypeConstruction.arrow_apply, probe_section_at]

private theorem bindPairs_le_iff {m : Nat} (env : Fin m → Behavior) (n : Nat)
    (body : Expr (Fin (m + 2 * n))) (xs : List Behavior) (z : Behavior) :
    applyList (Algebra.eval env (bindPairs n body)) xs ≤ z ↔
      ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
        applyList (Algebra.eval (packPairs env n ρ) body) xs ≤ z := by
  induction n with
  | zero =>
    exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    rw [bindPairs, ih]
    have step (ρ : Fin n → PairData) :
        applyList (Algebra.eval (packPairs env n ρ)
          (.app (.const .aConstructor) (body.bindFin.bindFin))) xs ≤ z ↔
          ∀ r s, Algebra.Admissible r s →
            applyList (Algebra.eval (packPairs env (n + 1) (Fin.cases (r, s) ρ)) body) xs ≤ z := by
      change applyList (app aConstructor (Algebra.eval (packPairs env n ρ)
        (body.bindFin.bindFin))) xs ≤ z ↔ _
      rw [aConstructor_head_le_iff]
      simp only [Expr.eval_bindFin_apply]
      rfl
    simp only [step]
    constructor
    · intro h ρ hρ
      have he : Fin.cases (ρ 0) (fun i => ρ i.succ) = ρ :=
        funext (fun i => Fin.cases rfl (fun _ => rfl) i)
      rw [← he]
      exact h (fun i => ρ i.succ) (fun i => hρ i.succ) (ρ 0).1 (ρ 0).2 (hρ 0)
    · intro h ρ hρ r s hrs
      apply h
      intro i
      exact Fin.cases hrs hρ i

/-- Comparisons in any applicative context quantify over one independent
admissible assignment for the whole argument and trailing stack. -/
theorem prenexRaw_head_le_iff {n : Nat} (t : ProbeType (Fin n)) (f z : Behavior) (xs : List Behavior) :
    applyList (app (prenexRaw t) f) xs ≤ z ↔
      ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
        applyList (app (probePair ρ t).1 f) xs ≤ z := by
  change applyList (Algebra.denote (Expr.closeFin (bindPairs n (prenexAction t).1))) (f :: xs) ≤ z ↔ _
  rw [Expr.denote_closeFin, bindPairs_le_iff]
  simp only [(eval_prenexAction _ _).1, applyList]

private theorem probePair_identity {α : Type} (t : ProbeType α) :
    probePair (fun _ => ((Algebra.denote .identity : Behavior), Algebra.denote .identity)) t =
      (Algebra.denote .identity, Algebra.denote .identity) := by
  induction t with
  | atom _ => rfl
  | arrow a b ha hb =>
    apply Prod.ext <;> apply ext <;> intro f <;> apply ext <;> intro x
    · rw [probe_retract_at, ha, hb]
      simp only [Behavior.identity_apply]
    · rw [probe_section_at, ha, hb]
      simp only [Behavior.identity_apply]

theorem prenexRaw_extensive {n : Nat} (a : ProbeType (Fin n)) (f : Behavior) :
    f ≤ app (prenexRaw a) f := by
  have h := (prenexRaw_head_le_iff a f _ []).mp le_rfl
    (fun _ => (Algebra.denote .identity, Algebra.denote .identity))
    (fun _ => Algebra.admissible_identity)
  simpa only [applyList, probePair_identity, Behavior.identity_apply] using h

/-- Every finite closed simply typed lambda-join term is fixed by the cast
which independently quantifies all its type atoms. -/
theorem prenexRaw_fixes_typed {n : Nat} {t : LambdaKappa 0} {a : ProbeType (Fin n)}
    (ht : t.HasType Fin.elim0 a) : app (prenexRaw a) (t.denote Fin.elim0) = t.denote Fin.elim0 := by
  apply le_antisymm ?_ (prenexRaw_extensive a _)
  apply (prenexRaw_head_le_iff _ _ _ []).mpr
  intro ρ hρ
  exact (rel_probePair a ρ hρ).1 _ _
    (fundamentalWith ht (fun i => (ρ i).2) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))

/-- For prenex closure the remaining premise is one attaining admissible
assignment per finite source. Composition is pointwise on assignments. -/
theorem prenexRaw_isClosure_of_attains {n : Nat} (t : ProbeType (Fin n))
    (hattain : ∀ b : Bohm 0, ∃ ρ : Fin n → PairData,
      (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) ∧
      app (prenexRaw t) (b.denote Fin.elim0) = app (probePair ρ t).1 (b.denote Fin.elim0)) :
    TypeConstruction.IsClosure (prenexRaw t) := by
  let Assignment := {ρ : Fin n → PairData // ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2}
  apply TypeConstruction.isClosure_of_finite_attainment (prenexRaw t)
    (fun ρ : Assignment => (probePair ρ.val t).1) (prenexRaw_extensive t)
  · intro x z
    have h := prenexRaw_head_le_iff t x z []
    exact ⟨fun hl ρ => h.mp hl ρ.val ρ.property, fun hi => h.mpr (fun ρ hρ => hi ⟨ρ, hρ⟩)⟩
  · intro b
    obtain ⟨ρ, hρ, h⟩ := hattain b
    exact ⟨⟨ρ, hρ⟩, h⟩
  · intro ρ σ
    apply le_of_app_le
    intro x
    have h := congrArg Prod.fst (probePair_comp t ρ.val σ.val)
    change app (composePair (probePair ρ.val t) (probePair σ.val t)).1 x ≤ _
    rw [← h]
    exact (prenexRaw_head_le_iff t x _ []).mp le_rfl
      (fun i => composePair (ρ.val i) (σ.val i))
      (fun i => Algebra.admissible_comp (ρ.property i) (σ.property i))

end Hstar.Hereditary
