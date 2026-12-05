module

public import Hstar.Hereditary.FunctorialClosure
public import Hstar.Hereditary.CodeCombinators
import Hstar.A.Reduction

/-!
# Inhabitants of casts with closure literals

A cast type over one bound atom is built from the atom, closure literals
`lit c`, and arrows (`CastType`). At a pair `(r, s)` it has a retraction
and a section (`CastType.pairAt`): the atom gives `(r, s)`, a literal
gives `(c, c)`, and an arrow `a -> b` gives
`(sec a -> ret b, ret a -> sec b)`. Its generator is any `g` with
`g r s = ret`, for example the code combinator generator of
`castTerm t`, built from `VAR`, `LIT c = K <c, c>` and `ARR`.

Which terms does `A g` fix? Codes use a logical relation with the identity
at `any` (`codeFundamental`). A literal `c` other than I needs a relation
that depends on polarity: at positive positions `x` is related to `y` when
`c x <= y`, and at negative positions when `x <= c y`. So the typing
judgment `CastType.Typed` tracks polarity. Application and abstraction
flip the polarity of the argument, and a type without literals may change
polarity freely. Bottom and joins are typed at types whose positive
literals on the result spine are strict and preserve joins
(`CastType.Joinable`).

Every term typed at a positive type, whose free variables are bound to
related values, is fixed by A at the generator (`CastType.fixes_typed`).
A free variable at a positive literal `c` may be bound to any fixed point
of `c`; at a negative literal, to anything. For example the box of a fixed
point of `c` is fixed by A at `boxOfGen c` (`boxOf_fixes`):

```text
      c v = v
-------------------
A (BOX_OF c) (C I v) = C I v
```

The generator of `castTerm t` is a `Fun`, and a `CastGen` exactly when
`t` is joinable at positive polarity (`castTerm_castGen`). So A at it is a
closure preserving finite joins.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-- Types over one bound atom with closure literals. -/
inductive CastType : Type
  | var : CastType
  | lit (c : Behavior) (hc : TypeConstruction.IsClosure c) : CastType
  | arrow (a b : CastType) : CastType

namespace CastType

/-- The retraction and section of a cast type at a pair. -/
def pairAt : CastType → Behavior → Behavior → Behavior × Behavior
  | .var, r, s => (r, s)
  | .lit c _, _, _ => (c, c)
  | .arrow a b, r, s =>
    (TypeConstruction.arrow (pairAt a r s).2 (pairAt b r s).1,
      TypeConstruction.arrow (pairAt a r s).1 (pairAt b r s).2)

/-- Types without literals. -/
def LitFree : CastType → Prop
  | .var => True
  | .lit _ _ => False
  | .arrow a b => LitFree a ∧ LitFree b

/-- Types whose positive literals on the result spine are strict and
preserve joins. -/
def Joinable : Bool → CastType → Prop
  | _, .var => True
  | pol, .lit c _ => pol = true → app c ⊥ = ⊥ ∧ PreservesJoin c
  | pol, .arrow _ b => Joinable pol b

/-- The logical relation at a cast type, given the section `s` of the
atom. Positive literals relate `x` to `y` when `c x <= y`, negative
literals when `x <= c y`. -/
def Rel : Bool → CastType → Behavior → Behavior → Behavior → Prop
  | _, .var, s, x, y => RelWith (fun _ : Unit => s) (.atom ()) x y
  | true, .lit c _, _, x, y => app c x ≤ y
  | false, .lit c _, _, x, y => x ≤ app c y
  | pol, .arrow a b, s, f, g => ∀ x y, Rel (!pol) a s x y → Rel pol b s (app f x) (app g y)

theorem Rel.mono {p : Bool} {t : CastType} {s x y x' y' : Behavior} (h : Rel p t s x y)
    (hx : x' ≤ x) (hy : y ≤ y') : Rel p t s x' y' := by
  induction t generalizing p x y x' y' with
  | var => exact RelWith.mono (t := .atom ()) h hx hy
  | lit c hc =>
    cases p
    · exact hx.trans (h.trans (app_mono le_rfl hy))
    · exact (app_mono le_rfl hx).trans (h.trans hy)
  | arrow a b _ hb =>
    intro u v huv
    exact hb (h u v huv) (app_mono hx le_rfl) (app_mono hy le_rfl)

private theorem top_app (x : Behavior) :
    app (Algebra.denote .top) x = Algebra.denote .top := by
  rw [denote_top, top_apply]

private theorem le_denote_top (x : Behavior) : x ≤ Algebra.denote .top := by
  rw [denote_top]
  exact _root_.le_top

theorem rel_top (p : Bool) (t : CastType) (s x : Behavior) :
    Rel p t s x (Algebra.denote .top) := by
  induction t generalizing p x with
  | var => rw [denote_top]; exact RelWith.top _ (.atom ()) x
  | lit c hc =>
    cases p
    · exact (le_denote_top x).trans (hc.extensive _)
    · exact le_denote_top _
  | arrow a b _ hb =>
    intro u v _
    rw [top_app]
    exact hb _ _

theorem rel_bot {p : Bool} {t : CastType} (hj : Joinable p t) (s y : Behavior) :
    Rel p t s ⊥ y := by
  induction t generalizing p y with
  | var => exact RelWith.bot _ (.atom ()) y
  | lit c hc =>
    cases p
    · exact _root_.bot_le
    · change app c ⊥ ≤ y
      rw [(hj rfl).1]
      exact _root_.bot_le
  | arrow a b _ hb =>
    intro u v _
    rw [bot_apply]
    exact hb hj _

theorem Rel.join {p : Bool} {t : CastType} (hj : Joinable p t) {s x y u v : Behavior}
    (h : Rel p t s x u) (h' : Rel p t s y v) : Rel p t s (x ⊔ y) (u ⊔ v) := by
  induction t generalizing p x y u v with
  | var => exact RelWith.join (t := .atom ()) h h'
  | lit c hc =>
    cases p
    · exact sup_le (h.trans (app_mono le_rfl le_sup_left))
        (h'.trans (app_mono le_rfl le_sup_right))
    · change app c (x ⊔ y) ≤ u ⊔ v
      rw [(hj rfl).2 x y]
      exact sup_le_sup h h'
  | arrow a b _ hb =>
    intro z w hzw
    rw [sup_app, sup_app]
    exact hb hj (h z w hzw) (h' z w hzw)

/-- Without literals the relation does not depend on polarity. -/
theorem rel_flip {t : CastType} (ht : LitFree t) (p q : Bool) (s x y : Behavior) :
    Rel p t s x y ↔ Rel q t s x y := by
  induction t generalizing p q x y with
  | var => exact Iff.rfl
  | lit c hc => exact ht.elim
  | arrow a b ha hb =>
    constructor
    · intro h u v huv
      exact (hb ht.2 p q _ _).mp (h u v ((ha ht.1 _ _ u v).mp huv))
    · intro h u v huv
      exact (hb ht.2 q p _ _).mp (h u v ((ha ht.1 _ _ u v).mp huv))

/-- The retraction sends related values below their right side, and the
section relates its output to its input. -/
theorem rel_pairAt (t : CastType) {r s : Behavior} (hrs : Algebra.Admissible r s) :
    (∀ x y, Rel true t s x y → app (pairAt t r s).1 x ≤ y) ∧
      (∀ y, Rel false t s (app (pairAt t r s).2 y) y) := by
  induction t with
  | var =>
    refine ⟨fun x y h => ?_, fun y => Or.inl le_rfl⟩
    rcases h with h | h
    · exact (app_mono le_rfl h).trans ((Algebra.admissible_iff _ _).mp hrs y)
    · rw [h]; exact _root_.le_top
  | lit c hc => exact ⟨fun x y h => h, fun y => le_rfl⟩
  | arrow a b ha hb =>
    constructor
    · intro f g h
      apply Algebra.le_of_app_le
      intro x
      change app (app (TypeConstruction.arrow (pairAt a r s).2 (pairAt b r s).1) f) x ≤ app g x
      rw [TypeConstruction.arrow_apply]
      exact hb.1 _ _ (h _ _ (ha.2 x))
    · intro f x y hxy
      change Rel false b s (app (app (TypeConstruction.arrow (pairAt a r s).1
        (pairAt b r s).2) f) x) (app f y)
      rw [TypeConstruction.arrow_apply]
      exact (hb.2 (app f y)).mono (app_mono le_rfl (app_mono le_rfl (ha.1 x y hxy))) le_rfl

theorem identity_le_pairAt (t : CastType) :
    Algebra.denote .identity ≤ (pairAt t (Algebra.denote .identity)
        (Algebra.denote .identity)).1 ∧
      Algebra.denote .identity ≤ (pairAt t (Algebra.denote .identity)
        (Algebra.denote .identity)).2 := by
  induction t with
  | var => exact ⟨le_rfl, le_rfl⟩
  | lit c hc =>
    have h : Algebra.denote .identity ≤ c := by
      apply le_of_app_le
      intro x
      rw [Behavior.identity_apply]
      exact hc.extensive x
    exact ⟨h, h⟩
  | arrow a b ha hb => exact ⟨identity_le_arrow ha.2 hb.1, identity_le_arrow ha.1 hb.2⟩

/-! ## Typed terms -/

/-- Polarized typing. A context assigns each variable a polarity and a
type; the argument of an application and the bound variable of an
abstraction have the opposite polarity. -/
inductive Typed : {m : Nat} → (Fin m → Bool × CastType) → LambdaKappa m → Bool → CastType → Prop
  | var {m : Nat} (Γ : Fin m → Bool × CastType) (v : Fin m) : Typed Γ (.var v) (Γ v).1 (Γ v).2
  | top {m : Nat} (Γ : Fin m → Bool × CastType) (p : Bool) (a : CastType) : Typed Γ .top p a
  | bot {m : Nat} (Γ : Fin m → Bool × CastType) {p : Bool} {a : CastType} (hj : Joinable p a) :
      Typed Γ .bot p a
  | join {m : Nat} {Γ : Fin m → Bool × CastType} {x y : LambdaKappa m} {p : Bool}
      {a : CastType} (hj : Joinable p a) :
      Typed Γ x p a → Typed Γ y p a → Typed Γ (.join x y) p a
  | app {m : Nat} {Γ : Fin m → Bool × CastType} {f x : LambdaKappa m} {p : Bool}
      {a b : CastType} : Typed Γ f p (.arrow a b) → Typed Γ x (!p) a → Typed Γ (.app f x) p b
  | lam {m : Nat} {Γ : Fin m → Bool × CastType} {body : LambdaKappa (m + 1)} {p : Bool}
      {a b : CastType} : Typed (Fin.cases ((!p), a) Γ) body p b → Typed Γ (.lam body) p (.arrow a b)
  | kon {m : Nat} {Γ : Fin m → Bool × CastType} {body : LambdaKappa m} {p : Bool}
      {a b : CastType} : Typed Γ body p b → Typed Γ (.kon body) p (.arrow a b)
  | flip {m : Nat} {Γ : Fin m → Bool × CastType} {t : LambdaKappa m} {p : Bool} {a : CastType}
      (ha : LitFree a) : Typed Γ t p a → Typed Γ t (!p) a

/-- Typed terms preserve the logical relation. -/
theorem fundamental {m : Nat} {Γ : Fin m → Bool × CastType} {t : LambdaKappa m} {p : Bool}
    {a : CastType} (ht : Typed Γ t p a) (s : Behavior) (env env' : Fin m → Behavior)
    (he : ∀ i, Rel (Γ i).1 (Γ i).2 s (env i) (env' i)) :
    Rel p a s (t.denote env) (t.denote env') := by
  induction ht with
  | var Γ v => exact he v
  | top Γ p a => exact rel_top p a s _
  | bot Γ hj =>
    change Rel _ _ s (Algebra.denote .bottom) _
    rw [denote_bottom]
    exact rel_bot hj s _
  | join hj _ _ ihx ihy =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join]
    exact (ihx env env' he).join hj (ihy env env' he)
  | app _ _ ihf ihx => exact (ihf env env' he) _ _ (ihx env env' he)
  | lam _ ih =>
    intro x y hxy
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    exact ih (Fin.cases x env) (Fin.cases y env') (fun i => Fin.cases hxy (fun j => he j) i)
  | kon _ ih =>
    intro x y _
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact ih env env' he
  | flip ha _ ih => exact (rel_flip ha _ _ s _ _).mp (ih env env' he)

/-- A value fixed by a literal is related to itself at positive polarity. -/
theorem rel_lit_fixed {c : Behavior} (hc : TypeConstruction.IsClosure c) {x : Behavior}
    (hx : app c x = x) (s : Behavior) : Rel true (.lit c hc) s x x :=
  hx.le

/-- Every value is related to itself at a negative literal. -/
theorem rel_lit_neg {c : Behavior} (hc : TypeConstruction.IsClosure c) (x s : Behavior) :
    Rel false (.lit c hc) s x x :=
  hc.extensive x

/-- Typed fixedness: a term typed at a positive cast type, with free
variables bound to self-related values, is fixed by A at the generator. -/
theorem fixes_typed {m : Nat} {Γ : Fin m → Bool × CastType} {t : LambdaKappa m} {a : CastType}
    (ht : Typed Γ t true a) (env : Fin m → Behavior)
    (he : ∀ s i, Rel (Γ i).1 (Γ i).2 s (env i) (env i)) {g : Behavior}
    (hg : ∀ r s, inst g r s = (pairAt a r s).1) :
    app (app aConstructor g) (t.denote env) = t.denote env := by
  apply le_antisymm
  · have h := (aConstructor_head_le_iff g [t.denote env] (t.denote env)).mpr
    simp only [applyList] at h
    apply h
    intro r s hrs
    rw [show app (app g r) s = _ from hg r s]
    exact (rel_pairAt a hrs).1 _ _ (fundamental ht s env env (he s))
  · have h := app_mono (identity_le_pairAt a).1 (le_refl (t.denote env))
    rw [Behavior.identity_apply, ← hg] at h
    exact h.trans (aBind_instance_le g [t.denote env] Algebra.admissible_identity)

end CastType

/-! ## Boxes -/

theorem boxOf_pairAt (c : Behavior) (hc : TypeConstruction.IsClosure c) (r s : Behavior) :
    inst (boxOfGen c) r s =
      (CastType.pairAt (.arrow (.arrow (.lit c hc) .var) .var) r s).1 := by
  rw [inst, boxOfGen_apply]
  rfl

/-- The box of a fixed point of `c` is fixed by A at `boxOfGen c`. -/
theorem boxOf_fixes (c : Behavior) (hc : TypeConstruction.IsClosure c) {v : Behavior}
    (hv : app c v = v) :
    app (app aConstructor (boxOfGen c))
        (app (app (Algebra.denote .c) (Algebra.denote .identity)) v) =
      app (app (Algebra.denote .c) (Algebra.denote .identity)) v := by
  let body : LambdaKappa 1 := .lam (.app (.var 0) (.var 1))
  have hbody : body.denote (fun _ => v) =
      app (app (Algebra.denote .c) (Algebra.denote .identity)) v := by
    apply ext
    intro f
    rw [LambdaKappa.denote_lam_apply]
    change app f v = Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c)
      (Algebra.denote .identity)) v) f
    rw [Algebra.c_apply]
    change app f v = app (app (Algebra.denote .identity) f) v
    rw [Behavior.identity_apply]
  rw [← hbody]
  have ht : CastType.Typed (fun _ : Fin 1 => (true, CastType.lit c hc)) body true
      (.arrow (.arrow (.lit c hc) .var) .var) :=
    .lam (.flip (p := false) trivial (.app (.var _ 0) (.var _ 1)))
  exact CastType.fixes_typed ht _ (fun s _ => CastType.rel_lit_fixed hc hv s)
    (boxOf_pairAt c hc)

/-! ## Combinator terms -/

/-- `LIT c = K <c, c>`. -/
def CodeCombinator.lit (c : Behavior) : Behavior :=
  app (Algebra.denote .k) (Algebra.pair c c)

/-- The combinator term of a cast type, built from `VAR`, `LIT c` and `ARR`. -/
def castTerm : CastType → Behavior
  | .var => CodeCombinator.var
  | .lit c _ => CodeCombinator.lit c
  | .arrow a b => app (app CodeCombinator.arr (castTerm a)) (castTerm b)

theorem castTerm_apply (t : CastType) (r s : Behavior) :
    app (castTerm t) (Algebra.pair r s) =
      Algebra.pair (CastType.pairAt t r s).1 (CastType.pairAt t r s).2 := by
  induction t with
  | var => rw [castTerm, CodeCombinator.var, Behavior.identity_apply]; rfl
  | lit c hc => rw [castTerm, CodeCombinator.lit, k_apply]; rfl
  | arrow a b ha hb =>
    rw [castTerm, CodeCombinator.arr_apply, ha, hb, CodeCombinator.pair_fst,
      CodeCombinator.pair_fst, CodeCombinator.pair_snd, CodeCombinator.pair_snd]
    rfl

theorem codeGen_castTerm (t : CastType) (r s : Behavior) :
    inst (app CodeCombinator.codeGen (castTerm t)) r s = (CastType.pairAt t r s).1 := by
  rw [inst, CodeCombinator.codeGen_apply, castTerm_apply, CodeCombinator.pair_fst]

theorem codeSec_castTerm (t : CastType) (r s : Behavior) :
    inst (app CodeCombinator.codeSec (castTerm t)) r s = (CastType.pairAt t r s).2 := by
  rw [inst, CodeCombinator.codeSec_apply, castTerm_apply, CodeCombinator.pair_snd]

private theorem castTerm_funs (t : CastType) :
    Fun true (app CodeCombinator.codeGen (castTerm t)) ∧
      Fun false (app CodeCombinator.codeSec (castTerm t)) := by
  induction t with
  | var =>
    exact ⟨.ret fun r s => codeGen_castTerm .var r s, .sec fun r s => codeSec_castTerm .var r s⟩
  | lit c hc =>
    exact ⟨.const true hc fun r s => codeGen_castTerm (.lit c hc) r s,
      .const false hc fun r s => codeSec_castTerm (.lit c hc) r s⟩
  | arrow a b ha hb =>
    refine ⟨.arrow true ha.2 hb.1 fun r s => ?_, .arrow false ha.1 hb.2 fun r s => ?_⟩
    · rw [codeGen_castTerm, codeSec_castTerm, codeGen_castTerm]; rfl
    · rw [codeSec_castTerm, codeGen_castTerm, codeSec_castTerm]; rfl

/-- The generator of every cast type term is covariant. -/
theorem castTerm_fun (t : CastType) : Fun true (app CodeCombinator.codeGen (castTerm t)) :=
  (castTerm_funs t).1

/-- The section generator of every cast type term is contravariant. -/
theorem castTerm_sec_fun (t : CastType) : Fun false (app CodeCombinator.codeSec (castTerm t)) :=
  (castTerm_funs t).2

/-- The generator of a cast type term whose positive result literals are
strict and preserve joins is a cast generator. -/
theorem castTerm_castGen {t : CastType} (ht : CastType.Joinable true t) :
    CastGen (app CodeCombinator.codeGen (castTerm t)) := by
  induction t with
  | var => exact .ret fun r s => codeGen_castTerm .var r s
  | lit c hc => exact .const hc (ht rfl).2 (ht rfl).1 fun r s => codeGen_castTerm (.lit c hc) r s
  | arrow a b _ hb =>
    exact .arrow (castTerm_funs a).2 (hb ht) fun r s => by
      rw [codeGen_castTerm, codeSec_castTerm, codeGen_castTerm]; rfl

/-- Typed fixedness for cast type terms. -/
theorem castTerm_fixes_typed {m : Nat} {Γ : Fin m → Bool × CastType} {t : LambdaKappa m}
    {a : CastType} (ht : CastType.Typed Γ t true a) (env : Fin m → Behavior)
    (he : ∀ s i, CastType.Rel (Γ i).1 (Γ i).2 s (env i) (env i)) :
    app (app aConstructor (app CodeCombinator.codeGen (castTerm a))) (t.denote env) =
      t.denote env :=
  CastType.fixes_typed ht env he (codeGen_castTerm a)

end Hstar.Hereditary
