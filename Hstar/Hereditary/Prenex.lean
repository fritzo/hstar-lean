module

public import Hstar.TypedCallbacks
import Hstar.Hereditary.Casts
public import Hstar.TypeClosure
import Hstar.A.ClosureCriteria
import Hstar.A.Basis
public import Hstar.A.Applications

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

@[expose] def prenexRaw {n : Nat} (t : ProbeType (Fin n)) : Behavior := Algebra.denote (prenexRawTerm t)

theorem prenexRaw_def {n : Nat} (t : ProbeType (Fin n)) :
    prenexRaw t = Algebra.denote (prenexRawTerm t) := rfl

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

/-- The bound of a nested binder is attained on any class of good pairs on
which every A is attained. -/
private theorem bindPairs_le_of_good (Good : PairData → Prop)
    (hA : ∀ (F : Behavior) (xs : List Behavior) (z : Behavior),
      (∀ r s, Algebra.Admissible r s → Good (r, s) → applyList (app (app F r) s) xs ≤ z) →
        applyList (app aConstructor F) xs ≤ z)
    {m : Nat} (env : Fin m → Behavior) (n : Nat)
    (body : Expr (Fin (m + 2 * n))) (xs : List Behavior) (z : Behavior)
    (h : ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) → (∀ i, Good (ρ i)) →
        applyList (Algebra.eval (packPairs env n ρ) body) xs ≤ z) :
    applyList (Algebra.eval env (bindPairs n body)) xs ≤ z := by
  induction n with
  | zero => exact h Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [bindPairs]
    apply ih
    intro ρ hρ hg
    change applyList (app aConstructor (Algebra.eval (packPairs env n ρ)
      (body.bindFin.bindFin))) xs ≤ z
    apply hA
    intro r s hrs hgood
    simp only [Expr.eval_bindFin_apply]
    apply h (Fin.cases (r, s) ρ)
    · intro i
      exact Fin.cases hrs hρ i
    · intro i
      exact Fin.cases hgood hg i

/-- Every trace of a nested binder is a trace of one admissible instance. -/
private theorem bindPairs_trace {m : Nat} (env : Fin m → Behavior) (n : Nat)
    (body : Expr (Fin (m + 2 * n))) (xs : List Behavior) (args : List Observation.Code)
    (h : args ∈ (applyList (Algebra.eval env (bindPairs n body)) xs).traces) :
    ∃ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) ∧
      args ∈ (applyList (Algebra.eval (packPairs env n ρ) body) xs).traces := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, h⟩
  | succ n ih =>
    rw [bindPairs] at h
    obtain ⟨ρ, hρ, h⟩ := ih _ h
    change args ∈ (applyList (app aConstructor (Algebra.eval (packPairs env n ρ)
      (body.bindFin.bindFin))) xs).traces at h
    obtain ⟨r, s, hrs, h⟩ := (aConstructor_head_trace_iff _ xs args).mp h
    simp only [Expr.eval_bindFin_apply] at h
    refine ⟨Fin.cases (r, s) ρ, fun i => Fin.cases hrs hρ i, ?_⟩
    exact h

/-- Comparisons in any applicative context quantify over one independent
admissible assignment for the whole argument and trailing stack. -/
theorem prenexRaw_head_le_iff {n : Nat} (t : ProbeType (Fin n)) (f z : Behavior) (xs : List Behavior) :
    applyList (app (prenexRaw t) f) xs ≤ z ↔
      ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
        applyList (app (probePair ρ t).1 f) xs ≤ z := by
  change applyList (Algebra.denote (Expr.closeFin (bindPairs n (prenexAction t).1))) (f :: xs) ≤ z ↔ _
  rw [Expr.denote_closeFin, bindPairs_le_iff]
  simp only [(eval_prenexAction _ _).1, applyList]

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


/-! ## Codes with a payload atom

A code over `Option (Fin n)` reads `none` as the payload type `any`. Its
pair is fixed to the identity pair and is not bound by A. The atoms
`some i` are bound independently, as in `prenexRaw`. -/

/-- The pair at a code atom: identity at `none`, the assigned pair at `some i`. -/
@[expose] def extendAssign {n : Nat} (ρ : Fin n → PairData) : Option (Fin n) → PairData
  | none => (Algebra.denote .identity, Algebra.denote .identity)
  | some i => ρ i

theorem extendAssign_admissible {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) (o : Option (Fin n)) :
    Algebra.Admissible (extendAssign ρ o).1 (extendAssign ρ o).2 := by
  cases o with
  | none => exact Algebra.admissible_identity
  | some i => exact hρ i

@[simp] theorem extendAssign_none {n : Nat} (ρ : Fin n → PairData) :
    extendAssign ρ none = (Algebra.denote .identity, Algebra.denote .identity) := rfl

@[simp] theorem extendAssign_some {n : Nat} (ρ : Fin n → PairData) (i : Fin n) :
    extendAssign ρ (some i) = ρ i := rfl

private def codeAction {n : Nat} :
    ProbeType (Option (Fin n)) → Expr (Fin (0 + 2 * n)) × Expr (Fin (0 + 2 * n))
  | .atom none => (.const .identity, .const .identity)
  | .atom (some i) => pairVars i
  | .arrow a b =>
    let pa := codeAction a
    let pb := codeAction b
    (.app (.app (.const .typeArrow) pa.2) pb.1,
     .app (.app (.const .typeArrow) pa.1) pb.2)

def codeRawTerm {n : Nat} (t : ProbeType (Option (Fin n))) : Term :=
  Expr.closeFin (bindPairs n (codeAction t).1)

/-- The raw A cast of a code with payload atoms. -/
@[expose] def codeRaw {n : Nat} (t : ProbeType (Option (Fin n))) : Behavior :=
  Algebra.denote (codeRawTerm t)

theorem codeRaw_def {n : Nat} (t : ProbeType (Option (Fin n))) :
    codeRaw t = Algebra.denote (codeRawTerm t) := rfl

private theorem eval_codeAction {n : Nat} (ρ : Fin n → PairData) (t : ProbeType (Option (Fin n))) :
    Algebra.eval (packPairs Fin.elim0 n ρ) (codeAction t).1 = (probePair (extendAssign ρ) t).1 ∧
      Algebra.eval (packPairs Fin.elim0 n ρ) (codeAction t).2 = (probePair (extendAssign ρ) t).2 := by
  induction t with
  | atom o =>
    cases o with
    | none => exact ⟨rfl, rfl⟩
    | some i => exact eval_pairVars ρ i
  | arrow a b ha hb =>
    simp only [codeAction, Algebra.eval, ha.1, ha.2, hb.1, hb.2]
    constructor <;> apply ext <;> intro f <;> apply ext <;> intro x
    · change app (app (TypeConstruction.arrow (probePair (extendAssign ρ) a).2
        (probePair (extendAssign ρ) b).1) f) x = _
      rw [TypeConstruction.arrow_apply, probe_retract_at]
    · change app (app (TypeConstruction.arrow (probePair (extendAssign ρ) a).1
        (probePair (extendAssign ρ) b).2) f) x = _
      rw [TypeConstruction.arrow_apply, probe_section_at]

/-- Comparisons in any applicative context quantify over one admissible
assignment to the bound atoms; payload atoms keep the identity pair. -/
theorem codeRaw_head_le_iff {n : Nat} (t : ProbeType (Option (Fin n))) (f z : Behavior)
    (xs : List Behavior) :
    applyList (app (codeRaw t) f) xs ≤ z ↔
      ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
        applyList (app (probePair (extendAssign ρ) t).1 f) xs ≤ z := by
  change applyList (Algebra.denote (Expr.closeFin (bindPairs n (codeAction t).1))) (f :: xs) ≤ z ↔ _
  rw [Expr.denote_closeFin, bindPairs_le_iff]
  simp only [(eval_codeAction _ _).1, applyList]

/-- Upper bounds for a code cast need only be checked on a class of good
pairs on which every A is attained. -/
theorem codeRaw_le_of_good (Good : PairData → Prop)
    (hA : ∀ (F : Behavior) (xs : List Behavior) (z : Behavior),
      (∀ r s, Algebra.Admissible r s → Good (r, s) → applyList (app (app F r) s) xs ≤ z) →
        applyList (app aConstructor F) xs ≤ z)
    {n : Nat} (t : ProbeType (Option (Fin n))) (f z : Behavior) (xs : List Behavior)
    (h : ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) → (∀ i, Good (ρ i)) →
        applyList (app (probePair (extendAssign ρ) t).1 f) xs ≤ z) :
    applyList (app (codeRaw t) f) xs ≤ z := by
  change applyList (Algebra.denote (Expr.closeFin (bindPairs n (codeAction t).1))) (f :: xs) ≤ z
  rw [Expr.denote_closeFin]
  apply bindPairs_le_of_good Good hA
  intro ρ hρ he
  simp only [(eval_codeAction _ _).1, applyList]
  exact h ρ hρ he

/-- Upper bounds for a code cast need only be checked on exact admissible
assignments. -/
theorem codeRaw_le_of_exact {n : Nat} (t : ProbeType (Option (Fin n))) (f z : Behavior)
    (xs : List Behavior)
    (h : ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
      (∀ i, Algebra.comp (ρ i).1 (ρ i).2 = Algebra.denote .identity) →
        applyList (app (probePair (extendAssign ρ) t).1 f) xs ≤ z) :
    applyList (app (codeRaw t) f) xs ≤ z := by
  refine codeRaw_le_of_good (fun p => Algebra.comp p.1 p.2 = Algebra.denote .identity) ?_ t f z xs h
  intro F xs z hF
  apply (aConstructor_head_le_iff_widthPair _ xs z).mpr
  intro k
  exact hF _ _ (widthPair_admissible k) (widthPair_exact k)

/-- Every trace of a code cast is a trace of one admissible instance. -/
theorem codeRaw_trace {n : Nat} (t : ProbeType (Option (Fin n))) (f : Behavior)
    (xs : List Behavior) (args : List Observation.Code)
    (h : args ∈ (applyList (app (codeRaw t) f) xs).traces) :
    ∃ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) ∧
      args ∈ (applyList (app (probePair (extendAssign ρ) t).1 f) xs).traces := by
  change args ∈ (applyList (Algebra.denote (Expr.closeFin (bindPairs n (codeAction t).1)))
    (f :: xs)).traces at h
  rw [Expr.denote_closeFin] at h
  obtain ⟨ρ, hρ, h⟩ := bindPairs_trace _ n _ _ args h
  simp only [(eval_codeAction _ _).1, applyList] at h
  exact ⟨ρ, hρ, h⟩

end Hstar.Hereditary
