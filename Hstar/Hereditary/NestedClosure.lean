module

public import Hstar.Hereditary.FunctorialClosure
import Hstar.JoinContinuity
import Hstar.Hereditary.CodeUniversal

/-!
# Generators with several bound atoms

A type with `n` bound atoms is presented by a generator taking `n` pairs,
`g r1 s1 ... rn sn`, and bound by nesting A:

```text
nestA 0 g = g
nestA (n + 1) g = A (fun r s => nestA n (g r s))
```

(`nestA`, `nestA_succ_apply`). Nested A is the join of the instances
`instN n g rho` over all admissible assignments `rho` of pairs to atoms
(`nestA_head_le_iff`, `nestA_head_trace_iff`). Upper bounds need only be
checked at assignments whose retractions preserve joins
(`nestA_le_of_joinPairs`). At one atom it is A itself (`nestA_one`), and
at codes with `n` atoms it is the simultaneous code cast
(`nestA_eq_codeRaw`).

The closure criterion of one atom carries over
(`isClosure_nestA_of_joinPairs`), and so do the unary relations `FunN n`
and `CastGenN n`: functors on assignments generated from the two actions
of each atom, constant closures, and arrows. Assignments compose
pointwise. A at every `CastGenN n` generator, nested `n` times, is a
closure that preserves finite joins (`CastGenN.isClosure`,
`CastGenN.preservesJoin`, `CastGenN.bot`). Each rule names one atom index,
so the Horn rules of one atom extend by indexing `COV`, `CONTRA` and
`CAST` with the number of atoms.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-- Apply a generator to the pairs of an assignment, in order. -/
def instN : (n : Nat) → Behavior → (Fin n → Behavior × Behavior) → Behavior
  | 0, g, _ => g
  | n + 1, g, ρ => instN n (app (app g (ρ 0).1) (ρ 0).2) (fun i => ρ i.succ)

/-- Nested A: `nestA 0 = I` and `nestA (n + 1) = fun g => A (fun r s => nestA n (g r s))`. -/
def nestA : Nat → Behavior
  | 0 => Algebra.denote .identity
  | n + 1 => app (app (Algebra.denote .b) aConstructor)
      (app (Algebra.denote .b) (app (Algebra.denote .b) (nestA n)))

/-- The generator `fun r s => N (g r s)`. -/
def postGen (N g : Behavior) : Behavior :=
  app (app (Algebra.denote .b) (app (Algebra.denote .b) N)) g

theorem postGen_apply (N g r s : Behavior) :
    app (app (postGen N g) r) s = app N (app (app g r) s) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b)
    (Algebra.app (Algebra.denote .b) N)) g) r) s = _
  rw [Algebra.b_apply, Algebra.b_apply]
  rfl

theorem nestA_zero_apply (g : Behavior) : app (nestA 0) g = g :=
  Behavior.identity_apply g

theorem nestA_succ_apply (n : Nat) (g : Behavior) :
    app (nestA (n + 1)) g = app aConstructor (postGen (nestA n) g) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b) aConstructor)
    (Algebra.app (Algebra.denote .b) (Algebra.app (Algebra.denote .b) (nestA n)))) g = _
  rw [Algebra.b_apply]
  rfl

theorem nestA_one (g : Behavior) : app (nestA 1) g = app aConstructor g := by
  rw [nestA_succ_apply]
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  rw [postGen_apply, nestA_zero_apply]

/-- The identity assignment. -/
def idN (n : Nat) : Fin n → Behavior × Behavior :=
  fun _ => (Algebra.denote .identity, Algebra.denote .identity)

/-- Assignments whose pairs are all admissible. -/
def AdmissibleN {n : Nat} (ρ : Fin n → Behavior × Behavior) : Prop :=
  ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2

/-- Assignments whose retractions all preserve binary joins. -/
def JoinN {n : Nat} (ρ : Fin n → Behavior × Behavior) : Prop :=
  ∀ i, PreservesJoin (ρ i).1

private theorem instN_cons {n : Nat} (g : Behavior) (p : Behavior × Behavior)
    (ρ : Fin n → Behavior × Behavior) :
    instN (n + 1) g (Fin.cons p ρ) = instN n (app (app g p.1) p.2) ρ := rfl

theorem nestA_head_le_iff (n : Nat) (g : Behavior) (xs : List Behavior) (z : Behavior) :
    applyList (app (nestA n) g) xs ≤ z ↔
      ∀ ρ : Fin n → Behavior × Behavior, AdmissibleN ρ → applyList (instN n g ρ) xs ≤ z := by
  induction n generalizing g with
  | zero =>
    rw [nestA_zero_apply]
    exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => i.elim0)⟩
  | succ n ih =>
    rw [nestA_succ_apply, aConstructor_head_le_iff]
    constructor
    · intro h ρ hρ
      have h1 := h (ρ 0).1 (ρ 0).2 (hρ 0)
      rw [postGen_apply, ih] at h1
      exact h1 _ (fun i => hρ i.succ)
    · intro h r s hrs
      rw [postGen_apply, ih]
      intro ρ hρ
      have h1 := h (Fin.cons (r, s) ρ) (Fin.cases hrs hρ)
      rwa [instN_cons] at h1

theorem nestA_head_trace_iff (n : Nat) (g : Behavior) (xs : List Behavior)
    (args : List Observation.Code) :
    args ∈ (applyList (app (nestA n) g) xs).traces ↔
      ∃ ρ : Fin n → Behavior × Behavior, AdmissibleN ρ ∧
        args ∈ (applyList (instN n g ρ) xs).traces := by
  induction n generalizing g with
  | zero =>
    rw [nestA_zero_apply]
    exact ⟨fun h => ⟨Fin.elim0, fun i => i.elim0, h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ n ih =>
    rw [nestA_succ_apply, aConstructor_head_trace_iff]
    constructor
    · rintro ⟨r, s, hrs, h⟩
      rw [postGen_apply, ih] at h
      obtain ⟨ρ, hρ, h⟩ := h
      exact ⟨Fin.cons (r, s) ρ, Fin.cases hrs hρ, h⟩
    · rintro ⟨ρ, hρ, h⟩
      refine ⟨(ρ 0).1, (ρ 0).2, hρ 0, ?_⟩
      rw [postGen_apply, ih]
      exact ⟨_, fun i => hρ i.succ, h⟩

theorem instN_le_nestA {n : Nat} (g : Behavior) (xs : List Behavior)
    {ρ : Fin n → Behavior × Behavior} (hρ : AdmissibleN ρ) :
    applyList (instN n g ρ) xs ≤ applyList (app (nestA n) g) xs :=
  (nestA_head_le_iff n g xs _).mp le_rfl ρ hρ

/-- Upper bounds for nested A need only be checked at admissible
assignments whose retractions preserve binary joins. -/
theorem nestA_le_of_joinPairs (n : Nat) (g : Behavior) (xs : List Behavior) (z : Behavior)
    (h : ∀ ρ : Fin n → Behavior × Behavior, AdmissibleN ρ → JoinN ρ →
      applyList (instN n g ρ) xs ≤ z) :
    applyList (app (nestA n) g) xs ≤ z := by
  induction n generalizing g with
  | zero =>
    rw [nestA_zero_apply]
    exact h Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
  | succ n ih =>
    rw [nestA_succ_apply]
    apply aConstructor_le_of_joinPairs
    intro r s hrs hr
    rw [postGen_apply]
    apply ih
    intro ρ hρ hj
    have h1 := h (Fin.cons (r, s) ρ) (Fin.cases hrs hρ) (Fin.cases hr hj)
    rwa [instN_cons] at h1

/-- Simultaneous code casts are nested A. -/
theorem nestA_eq_codeRaw {n : Nat} (t : Code n) {g : Behavior}
    (hg : ∀ ρ, instN n g ρ = (probePair (extendAssign ρ) t).1) :
    app (nestA n) g = codeRaw t := by
  apply ext
  intro f
  apply le_antisymm
  · have h := (nestA_head_le_iff n g [f] (app (codeRaw t) f)).mpr
    simp only [applyList] at h
    apply h
    intro ρ hρ
    rw [hg]
    exact (codeRaw_head_le_iff t f _ []).mp le_rfl ρ hρ
  · have h := (codeRaw_head_le_iff t f (app (app (nestA n) g) f) []).mpr
    simp only [applyList] at h
    apply h
    intro ρ hρ
    have h1 := instN_le_nestA g [f] hρ
    simp only [applyList] at h1
    rwa [hg] at h1

/-! ## Closure criterion -/

theorem isClosure_nestA_of_joinPairs (n : Nat) (g : Behavior)
    (he : ∃ ρ, AdmissibleN ρ ∧ Algebra.denote .identity ≤ instN n g ρ)
    (hj : ∀ ρ, AdmissibleN ρ → JoinN ρ → PreservesJoin (instN n g ρ))
    (hm : ∀ ρ σ, AdmissibleN ρ → JoinN ρ → AdmissibleN σ →
      Algebra.comp (instN n g ρ) (instN n g σ) ≤ app (nestA n) g) :
    TypeConstruction.IsClosure (app (nestA n) g) := by
  have hext (x : Behavior) : x ≤ app (app (nestA n) g) x := by
    obtain ⟨ρ, hρ, he⟩ := he
    have h := app_mono he (le_refl x)
    rw [Behavior.identity_apply] at h
    exact h.trans (instN_le_nestA g [x] hρ)
  apply TypeConstruction.isClosure_of_extensive_idempotent hext
  intro x
  apply le_antisymm ?_ (hext _)
  apply nestA_le_of_joinPairs n g [app (app (nestA n) g) x]
  intro ρ hρ hr
  simp only [applyList]
  have hb (σ : Fin n → Behavior × Behavior) (hσ : AdmissibleN σ) :
      app (instN n g ρ) (app (instN n g σ) x) ≤ app (app (nestA n) g) x := by
    have h := app_mono (hm ρ σ hρ hr hσ) (le_refl x)
    rwa [Behavior.comp_apply] at h
  apply (hj ρ hρ hr).app_le_of_trace_cover
  · exact ⟨_, hb (idN n) (fun _ => Algebra.admissible_identity)⟩
  · intro args hargs
    obtain ⟨σ, hσ, ht⟩ := (nestA_head_trace_iff n g [x] args).mp hargs
    exact ⟨_, ht, hb σ hσ⟩

theorem nestA_preservesJoin_of_joinPairs (n : Nat) (g : Behavior)
    (hj : ∀ ρ, AdmissibleN ρ → JoinN ρ → PreservesJoin (instN n g ρ)) :
    PreservesJoin (app (nestA n) g) := by
  intro x y
  apply le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  apply nestA_le_of_joinPairs n g [x ⊔ y]
  intro ρ hρ hr
  simp only [applyList]
  rw [hj ρ hρ hr]
  exact sup_le_sup (instN_le_nestA g [x] hρ) (instN_le_nestA g [y] hρ)

theorem nestA_bot_of_joinPairs (n : Nat) (g : Behavior)
    (hb : ∀ ρ, AdmissibleN ρ → JoinN ρ → app (instN n g ρ) ⊥ = ⊥) :
    app (app (nestA n) g) ⊥ = ⊥ := by
  apply le_antisymm ?_ _root_.bot_le
  apply nestA_le_of_joinPairs n g [⊥]
  intro ρ hρ hr
  simp only [applyList]
  rw [hb ρ hρ hr]

/-! ## Functors on assignments -/

/-- Pointwise composite of assignments: `(r, s) (t, u) = (r o t, u o s)`. -/
def compN {n : Nat} (ρ σ : Fin n → Behavior × Behavior) : Fin n → Behavior × Behavior :=
  fun i => (Algebra.comp (ρ i).1 (σ i).1, Algebra.comp (σ i).2 (ρ i).2)

theorem AdmissibleN.comp {n : Nat} {ρ σ : Fin n → Behavior × Behavior} (hρ : AdmissibleN ρ)
    (hσ : AdmissibleN σ) : AdmissibleN (compN ρ σ) :=
  fun i => Algebra.admissible_comp (hρ i) (hσ i)

/-- Functors on assignments: covariant for `true`, contravariant for `false`. -/
inductive FunN (n : Nat) : Bool → Behavior → Prop
  | ret {g : Behavior} (i : Fin n) (hg : ∀ ρ, instN n g ρ = (ρ i).1) : FunN n true g
  | sec {g : Behavior} (i : Fin n) (hg : ∀ ρ, instN n g ρ = (ρ i).2) : FunN n false g
  | const (pol : Bool) {g c : Behavior} (hc : TypeConstruction.IsClosure c)
      (hg : ∀ ρ, instN n g ρ = c) : FunN n pol g
  | arrow (pol : Bool) {a b g : Behavior} : FunN n (!pol) a → FunN n pol b →
      (∀ ρ, instN n g ρ = TypeConstruction.arrow (instN n a ρ) (instN n b ρ)) → FunN n pol g

/-- Cast generators with `n` atoms. -/
inductive CastGenN (n : Nat) : Behavior → Prop
  | ret {g : Behavior} (i : Fin n) (hg : ∀ ρ, instN n g ρ = (ρ i).1) : CastGenN n g
  | const {g c : Behavior} (hc : TypeConstruction.IsClosure c) (hj : PreservesJoin c)
      (hb : app c ⊥ = ⊥) (hg : ∀ ρ, instN n g ρ = c) : CastGenN n g
  | arrow {a b g : Behavior} : FunN n false a → CastGenN n b →
      (∀ ρ, instN n g ρ = TypeConstruction.arrow (instN n a ρ) (instN n b ρ)) → CastGenN n g

private theorem comp_closure {c : Behavior} (hc : TypeConstruction.IsClosure c) :
    Algebra.comp c c = c := by
  apply ext
  intro x
  rw [Behavior.comp_apply, hc.idempotent]

theorem FunN.functorial {n : Nat} {pol : Bool} {g : Behavior} (h : FunN n pol g)
    (ρ σ : Fin n → Behavior × Behavior) :
    instN n g (compN ρ σ) =
      if pol then Algebra.comp (instN n g ρ) (instN n g σ)
      else Algebra.comp (instN n g σ) (instN n g ρ) := by
  induction h with
  | ret i hg => simp only [hg, compN, ite_true]
  | sec i hg => simp only [hg, compN, Bool.false_eq_true, ite_false]
  | const pol hc hg =>
    cases pol <;> simp only [hg, comp_closure hc, Bool.false_eq_true, ite_true, ite_false]
  | arrow pol _ _ hg iha ihb =>
    cases pol
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at iha ihb ⊢
      rw [hg, hg, hg, arrow_comp, iha, ihb]
    · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at iha ihb ⊢
      rw [hg, hg, hg, arrow_comp, iha, ihb]

theorem FunN.extensive {n : Nat} {pol : Bool} {g : Behavior} (h : FunN n pol g) :
    Algebra.denote .identity ≤ instN n g (idN n) := by
  induction h with
  | ret i hg => rw [hg]; rfl
  | sec i hg => rw [hg]; rfl
  | const _ hc hg =>
    rw [hg]
    apply le_of_app_le
    intro x
    rw [Behavior.identity_apply]
    exact hc.extensive x
  | arrow _ _ _ hg iha ihb => rw [hg]; exact identity_le_arrow iha ihb

theorem CastGenN.funN {n : Nat} {g : Behavior} (h : CastGenN n g) : FunN n true g := by
  induction h with
  | ret i hg => exact .ret i hg
  | const hc _ _ hg => exact .const true hc hg
  | arrow ha _ hg ihb => exact .arrow true ha ihb hg

theorem CastGenN.inst_preservesJoin {n : Nat} {g : Behavior} (h : CastGenN n g)
    {ρ : Fin n → Behavior × Behavior} (hρ : JoinN ρ) : PreservesJoin (instN n g ρ) := by
  induction h with
  | ret i hg => rw [hg]; exact hρ i
  | const _ hj _ hg => rw [hg]; exact hj
  | arrow _ _ hg ihb => rw [hg]; exact arrow_preservesJoin _ ihb

theorem CastGenN.inst_bot {n : Nat} {g : Behavior} (h : CastGenN n g)
    {ρ : Fin n → Behavior × Behavior} (hρ : AdmissibleN ρ) : app (instN n g ρ) ⊥ = ⊥ := by
  induction h with
  | ret i hg =>
    rw [hg]
    exact le_antisymm ((app_mono le_rfl _root_.bot_le).trans
      ((Algebra.admissible_iff _ _).mp (hρ i) ⊥)) _root_.bot_le
  | const _ _ hb hg => rw [hg]; exact hb
  | arrow _ _ hg ihb => rw [hg]; exact arrow_bot _ ihb

/-- Nested A at every cast generator with `n` atoms is a closure. -/
theorem CastGenN.isClosure {n : Nat} {g : Behavior} (h : CastGenN n g) :
    TypeConstruction.IsClosure (app (nestA n) g) := by
  apply isClosure_nestA_of_joinPairs
  · exact ⟨idN n, fun _ => Algebra.admissible_identity, h.funN.extensive⟩
  · intro ρ _ hr
    exact h.inst_preservesJoin hr
  · intro ρ σ hρ _ hσ
    have hl := h.funN.functorial ρ σ
    simp only [ite_true] at hl
    rw [← hl]
    exact instN_le_nestA g [] (hρ.comp hσ)

/-- Nested A at every cast generator with `n` atoms preserves binary joins. -/
theorem CastGenN.preservesJoin {n : Nat} {g : Behavior} (h : CastGenN n g) :
    PreservesJoin (app (nestA n) g) :=
  nestA_preservesJoin_of_joinPairs n g fun _ _ hr => h.inst_preservesJoin hr

/-- Nested A at every cast generator with `n` atoms is strict. -/
theorem CastGenN.bot {n : Nat} {g : Behavior} (h : CastGenN n g) :
    app (app (nestA n) g) ⊥ = ⊥ :=
  nestA_bot_of_joinPairs n g fun _ hρ _ => h.inst_bot hρ

/-- One-atom cast generators are cast generators with one atom. -/
theorem CastGen.castGenN {g : Behavior} (h : CastGen g) : CastGenN 1 g := by
  have hf {pol : Bool} {a : Behavior} (ha : Fun pol a) : FunN 1 pol a := by
    induction ha with
    | ret hg => exact .ret 0 fun ρ => hg _ _
    | sec hg => exact .sec 0 fun ρ => hg _ _
    | const pol hc hg => exact .const pol hc fun ρ => hg _ _
    | arrow pol _ _ hg iha ihb => exact .arrow pol iha ihb fun ρ => hg _ _
  induction h with
  | ret hg => exact .ret 0 fun ρ => hg _ _
  | const hc hj hb hg => exact .const hc hj hb fun ρ => hg _ _
  | arrow ha _ hg ihb => exact .arrow (hf ha) ihb fun ρ => hg _ _

end Hstar.Hereditary
