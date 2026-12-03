module

public import Hstar.Hereditary.Prenex
public import Hstar.Polynomial.Types
public import Hstar.Hereditary.Casts
import Hstar.Hereditary.PrenexClosure

/-!
# Codes with payload atoms

A code is a simple type over `Option (Fin n)`. The atom `none` is the
payload type `any`; its pair is the identity pair and A does not bind it.
The atoms `some i` are bound independently, as in `prenexRaw`.

This module proves the parts of the code theory which follow from the
existing logical relation and the existing polynomial interface:

* typed fixedness for finite terms with closed payloads at `any` positions,
  for every code, with no polarity condition;
* the prenex, one-atom hereditary and polynomial casts are instances of the
  code cast `codeRaw`.

Closure of `codeRaw` for codes outside these families is not proved here.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

abbrev Code (n : Nat) := ProbeType (Option (Fin n))

namespace Code

/-- The payload type `any`. -/
abbrev any {n : Nat} : Code n := .atom none

/-- The bound type variable with index `i`. -/
abbrev var {n : Nat} (i : Fin n) : Code n := .atom (some i)

/-- Polarity of `any` occurrences: `AnyAt pol t` says that `any` occurs in
`t` only at positions of polarity `pol` (true is positive). -/
def AnyAt {n : Nat} : Bool → Code n → Prop
  | pol, .atom none => pol = true
  | _, .atom (some _) => True
  | pol, .arrow a b => AnyAt (!pol) a ∧ AnyAt pol b

/-- Every occurrence of `any` is positive. -/
def Positive {n : Nat} (t : Code n) : Prop := AnyAt true t

end Code

/-- Relabel the atoms of a type. -/
def mapAtoms {α β : Type} (f : α → β) : ProbeType α → ProbeType β
  | .atom i => .atom (f i)
  | .arrow a b => .arrow (mapAtoms f a) (mapAtoms f b)

theorem probePair_mapAtoms {α β : Type} (f : α → β) (ρ : β → PairData) (t : ProbeType α) :
    probePair ρ (mapAtoms f t) = probePair (fun i => ρ (f i)) t := by
  induction t with
  | atom i => rfl
  | arrow a b ha hb =>
    change arrowPair (probePair ρ (mapAtoms f a)) (probePair ρ (mapAtoms f b)) =
      arrowPair (probePair (fun i => ρ (f i)) a) (probePair (fun i => ρ (f i)) b)
    rw [ha, hb]

theorem mapAtoms_mapAtoms {α β γ : Type} (f : α → β) (g : β → γ) (t : ProbeType α) :
    mapAtoms g (mapAtoms f t) = mapAtoms (fun i => g (f i)) t := by
  induction t with
  | atom i => rfl
  | arrow a b ha hb => simp only [mapAtoms, ha, hb]

theorem extendAssign_identity {n : Nat} :
    extendAssign (fun _ : Fin n => ((Algebra.denote .identity : Behavior), Algebra.denote .identity)) =
      fun _ => (Algebra.denote .identity, Algebra.denote .identity) := by
  funext o
  cases o <;> rfl

theorem codeRaw_extensive {n : Nat} (t : Code n) (f : Behavior) : f ≤ app (codeRaw t) f := by
  have h := (codeRaw_head_le_iff t f _ []).mp le_rfl
    (fun _ => (Algebra.denote .identity, Algebra.denote .identity))
    (fun _ => Algebra.admissible_identity)
  simpa only [applyList, extendAssign_identity, probePair_identity,
    Behavior.identity_apply] using h

theorem transport_le_codeRaw {n : Nat} (t : Code n) {ρ : Fin n → PairData}
    (hρ : ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) (f : Behavior) :
    app (probePair (extendAssign ρ) t).1 f ≤ app (codeRaw t) f :=
  (codeRaw_head_le_iff t f _ []).mp le_rfl ρ hρ

/-! ## Typed fixedness -/

/-- Simple typing over codes. A term whose denotation does not depend on
its environment may stand at a payload position `any`. -/
inductive CodeTyped {n : Nat} : {m : Nat} → (Fin m → Code n) → LambdaKappa m → Code n → Prop
  | var {m : Nat} (Γ : Fin m → Code n) (v : Fin m) : CodeTyped Γ (.var v) (Γ v)
  | bot {m : Nat} (Γ : Fin m → Code n) (a : Code n) : CodeTyped Γ .bot a
  | top {m : Nat} (Γ : Fin m → Code n) (a : Code n) : CodeTyped Γ .top a
  | app {m : Nat} {Γ : Fin m → Code n} {f x : LambdaKappa m} {a b : Code n} :
      CodeTyped Γ f (.arrow a b) → CodeTyped Γ x a → CodeTyped Γ (.app f x) b
  | join {m : Nat} {Γ : Fin m → Code n} {x y : LambdaKappa m} {a : Code n} :
      CodeTyped Γ x a → CodeTyped Γ y a → CodeTyped Γ (.join x y) a
  | lam {m : Nat} {Γ : Fin m → Code n} {body : LambdaKappa (m + 1)} {a b : Code n} :
      CodeTyped (Fin.cases a Γ) body b → CodeTyped Γ (.lam body) (.arrow a b)
  | kon {m : Nat} {Γ : Fin m → Code n} {body : LambdaKappa m} {a b : Code n} :
      CodeTyped Γ body b → CodeTyped Γ (.kon body) (.arrow a b)
  | payload {m : Nat} (Γ : Fin m → Code n) (t : LambdaKappa m)
      (closed : ∀ env env' : Fin m → Behavior, t.denote env = t.denote env') :
      CodeTyped Γ t Code.any

theorem CodeTyped.of_hasType {n m : Nat} {Γ : Fin m → Code n} {t : LambdaKappa m} {a : Code n}
    (h : t.HasType Γ a) : CodeTyped Γ t a := by
  induction h with
  | var Γ v => exact .var Γ v
  | bot Γ a => exact .bot Γ a
  | top Γ a => exact .top Γ a
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hx hy => exact .join hx hy
  | lam _ hb => exact .lam hb
  | kon _ hb => exact .kon hb

/-- The logical relation with the identity section at `any` is preserved
by every code-typed term. -/
theorem codeFundamental {n m : Nat} {Γ : Fin m → Code n} {t : LambdaKappa m} {a : Code n}
    (ht : CodeTyped Γ t a) (sec : Option (Fin n) → Behavior)
    (hsec : sec none = Algebra.denote .identity) (env env' : Fin m → Behavior)
    (he : ∀ i, RelWith sec (Γ i) (env i) (env' i)) :
    RelWith sec a (t.denote env) (t.denote env') := by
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
  | app _ _ ihf ihx => exact (ihf env env' he) _ _ (ihx env env' he)
  | join _ _ ihx ihy =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join]
    exact (ihx env env' he).join (ihy env env' he)
  | lam _ ih =>
    intro x y hxy
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    exact ih (Fin.cases x env) (Fin.cases y env') (fun i => Fin.cases hxy (fun j => he j) i)
  | kon _ ih =>
    intro x y _
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact ih env env' he
  | payload Γ t closed =>
    left
    rw [hsec, Behavior.identity_apply, closed env env']

/-- Typed fixedness for codes: every finite closed code-typed term, with
closed payloads at `any` positions, is fixed by the code cast. No polarity
condition is needed. -/
theorem codeRaw_fixes_typed {n : Nat} {t : LambdaKappa 0} {a : Code n}
    (ht : CodeTyped Fin.elim0 t a) : app (codeRaw a) (t.denote Fin.elim0) = t.denote Fin.elim0 := by
  apply le_antisymm ?_ (codeRaw_extensive a _)
  apply (codeRaw_head_le_iff _ _ _ []).mpr
  intro ρ hρ
  exact (rel_probePair a (extendAssign ρ) (extendAssign_admissible hρ)).1 _ _
    (codeFundamental ht (fun o => (extendAssign ρ o).2) rfl Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i))

/-! ## Bridges to the existing casts -/

private theorem eq_of_head_le_iff {x y : Behavior}
    (h : ∀ f z, app x f ≤ z ↔ app y f ≤ z) : x = y := by
  apply ext
  intro f
  exact le_antisymm ((h f _).mpr le_rfl) ((h f _).mp le_rfl)

/-- Prenex casts are codes without payload atoms. -/
theorem codeRaw_ofPrenex {n : Nat} (t : ProbeType (Fin n)) :
    codeRaw (mapAtoms some t) = prenexRaw t := by
  apply eq_of_head_le_iff
  intro f z
  have h1 := codeRaw_head_le_iff (mapAtoms some t) f z []
  have h2 := prenexRaw_head_le_iff t f z []
  simp only [applyList, probePair_mapAtoms] at h1 h2
  exact h1.trans h2.symm

/-- One-atom hereditary casts are codes over one bound atom. -/
theorem codeRaw_ofHereditary (t : TypeCode) :
    codeRaw (mapAtoms (fun _ => some (0 : Fin 1)) t) = raw t := by
  apply eq_of_head_le_iff
  intro f z
  have h1 := codeRaw_head_le_iff (mapAtoms (fun _ => some (0 : Fin 1)) t) f z []
  have h2 := raw_head_le_iff t f z []
  simp only [applyList, probePair_mapAtoms] at h1 h2
  rw [h1, h2]
  constructor
  · intro h r s hrs
    exact h (fun _ => (r, s)) (fun _ => hrs)
  · intro h ρ hρ
    exact h (ρ 0).1 (ρ 0).2 (hρ 0)

/-- The handler type `any -> ... -> any -> a` with `k` payload slots. -/
def handlerCode (k : Nat) : Code 1 := Nat.rec (Code.var 0) (fun _ c => .arrow Code.any c) k

/-- The Church polynomial type with handlers of the given payload arities.
The handler of index `m - 1` is the first argument, matching
`Polynomial.Cast.transport_apply`. -/
def polyCode : (m : Nat) → (Fin m → Nat) → Code 1
  | 0, _ => Code.var 0
  | m + 1, arity => .arrow (handlerCode (arity (Fin.last m))) (polyCode m (fun i => arity i.castSucc))

theorem handlerCode_positive (k : Nat) : Code.AnyAt false (handlerCode k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨rfl, ih⟩

theorem polyCode_positive (m : Nat) (arity : Fin m → Nat) : Code.Positive (polyCode m arity) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨handlerCode_positive _, ih _⟩

private theorem handler_section_apply (r s : Behavior) (k : Nat) (h : Behavior) (xs : List Behavior)
    (hx : xs.length = k) :
    applyList (app (probePair (extendAssign (fun _ : Fin 1 => (r, s))) (handlerCode k)).2 h) xs =
      app s (applyList h xs) := by
  induction k generalizing h xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hx
    rfl
  | succ k ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      change applyList (app (app (probePair _ (.arrow Code.any (handlerCode k))).2 h) x) xs = _
      rw [probe_section_at]
      change applyList (app (probePair _ (handlerCode k)).2
        (app h (app (Algebra.denote .identity) x))) xs = _
      rw [Behavior.identity_apply, ih _ xs (Nat.succ.inj hx)]
      rfl

private theorem handler_section (r s : Behavior) (k : Nat) :
    (probePair (extendAssign (fun _ : Fin 1 => (r, s))) (handlerCode k)).2 = Polynomial.post k s := by
  apply ext
  intro h
  have he (env : Fin k → Behavior) := (handler_section_apply r s k h (List.ofFn env).reverse
    (by simp)).trans (Polynomial.post_apply k s h _ (by simp)).symm
  exact le_antisymm (le_of_applyList_fin k _ _ (fun env => (he env).le))
    (le_of_applyList_fin k _ _ (fun env => (he env).ge))

theorem polyCode_transport_apply (r s : Behavior) :
    ∀ (m : Nat) (arity : Fin m → Nat) (f : Behavior) (env : Fin m → Behavior),
      applyList (app (probePair (extendAssign (fun _ : Fin 1 => (r, s))) (polyCode m arity)).1 f)
          (List.ofFn env).reverse =
        app r (applyList f (List.ofFn (Polynomial.handlers arity s env)).reverse)
  | 0, _, f, _ => rfl
  | m + 1, arity, f, env => by
    simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    change applyList (app (app (probePair _ (.arrow _ _)).1 f) (env (Fin.last m))) _ = _
    rw [probe_retract_at, handler_section]
    exact polyCode_transport_apply r s m (fun i => arity i.castSucc) _ (fun i => env i.castSucc)

/-- The code cast of a Church polynomial type satisfies the polynomial cast
interface. -/
def polyCast (m : Nat) (arity : Fin m → Nat) : Polynomial.Cast arity where
  raw := codeRaw (polyCode m arity)
  transport r s := (probePair (extendAssign (fun _ : Fin 1 => (r, s))) (polyCode m arity)).1
  transport_apply r s f env := polyCode_transport_apply r s m arity f env
  head_le_iff f xs z := by
    rw [codeRaw_head_le_iff]
    constructor
    · intro h r s hrs
      exact h (fun _ => (r, s)) (fun _ => hrs)
    · intro h ρ hρ
      have he : ρ = fun _ => ((ρ 0).1, (ρ 0).2) := funext (fun i => by rw [Subsingleton.elim i 0])
      rw [he]
      exact h (ρ 0).1 (ρ 0).2 (hρ 0)

/-- Polynomial casts are codes whose payload atoms are handler arguments. -/
theorem codeRaw_polyCode (m : Nat) (arity : Fin m → Nat) :
    codeRaw (polyCode m arity) = Polynomial.raw arity :=
  (polyCast m arity).raw_eq

/-- Closure for the code cast of a Church polynomial type. -/
theorem codeRaw_polyCode_isClosure (m : Nat) (arity : Fin m → Nat) :
    TypeConstruction.IsClosure (codeRaw (polyCode m arity)) := by
  rw [codeRaw_polyCode]
  exact Polynomial.raw_closure arity

theorem codeRaw_polyCode_preservesJoin (m : Nat) (arity : Fin m → Nat) :
    PreservesJoin (codeRaw (polyCode m arity)) := by
  rw [codeRaw_polyCode]
  exact Polynomial.raw_preservesJoin arity

/-- Closure for every code without payload atoms, over any number of
bound atoms. -/
theorem codeRaw_ofPrenex_isClosure {n : Nat} (t : ProbeType (Fin n)) :
    TypeConstruction.IsClosure (codeRaw (mapAtoms some t)) := by
  rw [codeRaw_ofPrenex]
  exact prenexRaw_isClosure t

end Hstar.Hereditary
