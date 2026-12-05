module

public import Hstar.Hereditary.CodeNegativeFixed
import Hstar.Hereditary.CodeReadback
import Hstar.Div
import Hstar.AdjointPairs
import Hstar.CallbackObservations

/-!
# Self-related fixed points

A value `x` is self-related at a code `t` when it is related to itself by
the logical relation `RelWith` for every choice of sections at the bound
atoms, with the identity at `any` (`SelfRel`). Self-related values are
fixed by the code cast (`SelfRel.fixed`), and self-related values are
closed under application by the definition of the relation at arrows
(`SelfRel.app`). So the application rule for fixed points reduces to one
question about each code: is every fixed point self-related?

This holds in two families:

* positive codes, where fixed points are covers by typed terms, and the
  relation passes from typed terms to what they cover
  (`selfRel_of_typedCover`);
* codes whose bound atoms occur only positively, where the cast is the
  instance at `(DIV, BOT)` and that instance is self-related
  (`selfRel_of_boundAt`).

Hence the application rule holds whenever both `a -> b` and `a` lie in one
of these families (`codeRaw_fixed_app_of_selfRel`). This settles, for
example, `((a -> any) -> a) -> a -> a` (`negAnyArg_app_fixed`), whose
domain `(a -> any) -> a` has a fixed point that the section at
`(DIV, BOT)` sends to BOT.

Without restriction on the code, every fixed point is related to itself at
the section of each Galois connection (`rel_of_fixed_galois`): there the
relation is exactly the graph of the retraction (`rel_galois_iff`). So the
instance of the cast at `b` at every Galois pair already sends `f x` below
`f x` (`codeRaw_app_galois_le`). The generic pair of the reduction
machine is a Galois insertion for contextual order, and
`Hstar.Hereditary.CodeGenericApplication` uses one such pair per bound
atom to prove the rule at every code. Whether every fixed point is
self-related remains open.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)

/-- Sections at a code: the identity at `any` and `σ i` at the atom `i`. -/
def anySec {n : Nat} (σ : Fin n → Behavior) : Option (Fin n) → Behavior
  | none => Algebra.denote .identity
  | some i => σ i

/-- `x` is related to itself at `t` for every choice of sections. -/
def SelfRel {n : Nat} (t : Code n) (x : Behavior) : Prop :=
  ∀ σ : Fin n → Behavior, RelWith (anySec σ) t x x

private theorem sec_extendAssign {n : Nat} (ρ : Fin n → PairData) :
    (fun o => (extendAssign ρ o).2) = anySec (fun i => (ρ i).2) := by
  funext o
  cases o <;> rfl

/-- Self-related values are fixed by the code cast. -/
theorem SelfRel.fixed {n : Nat} {t : Code n} {x : Behavior} (h : SelfRel t x) :
    app (codeRaw t) x = x := by
  apply le_antisymm ?_ (codeRaw_extensive t x)
  apply (codeRaw_head_le_iff t x x []).mpr
  intro ρ hρ
  have hr := (rel_probePair t (extendAssign ρ) (extendAssign_admissible hρ)).1 x x
  rw [sec_extendAssign] at hr
  exact hr (h _)

/-- Self-related values are closed under application. -/
theorem SelfRel.app {n : Nat} {a b : Code n} {f x : Behavior} (hf : SelfRel (.arrow a b) f)
    (hx : SelfRel a x) : SelfRel b (Behavior.app f x) :=
  fun σ => hf σ x x (hx σ)

/-! ## Positive codes -/

private theorem exists_code_rep (x : Behavior) : ∃ t : Observation.Code, ofCode t = x := by
  induction x using Quotient.inductionOn with | h t
  exact ⟨t, rfl⟩

/-- The relation passes to a value from values covering its observations. -/
theorem rel_of_cover {α : Type} (sec : α → Behavior) (t : ProbeType α) {f y : Behavior}
    (h : ∀ c : Observation.Context, c.act f ≠ ⊥ → ∃ u, RelWith sec t u y ∧ c.act u ≠ ⊥) :
    RelWith sec t f y := by
  induction t generalizing f y with
  | atom i =>
    by_cases hy : y = TOP
    · exact Or.inr hy
    · left
      apply le_of_context_ne_bot
      intro c hc
      obtain ⟨u, hu, hcu⟩ := h c hc
      have hu : u ≤ app (sec i) y := hu.resolve_right hy
      intro hz
      exact hcu (((c.act_mono hu).trans_eq hz).antisymm _root_.bot_le)
  | arrow a b _ hb =>
    intro x x' hx
    apply hb
    intro c hc
    obtain ⟨tx, rfl⟩ := exists_code_rep x
    let c1 : Observation.Context := c.compose (.appLeft .hole tx)
    have h1 (u : Behavior) : c1.act u = c.act (Behavior.app u (ofCode tx)) := by
      rw [Observation.Context.act_compose]
      rfl
    obtain ⟨u, hu, hcu⟩ := h c1 (by rwa [h1])
    rw [h1] at hcu
    exact ⟨_, hu _ _ hx, hcu⟩

/-- Covers by code-typed terms are self-related. -/
theorem selfRel_of_typedCover {n : Nat} {t : Code n} {f : Behavior} (h : CodeTypedCover t f) :
    SelfRel t f := by
  intro σ
  apply rel_of_cover
  intro c hc
  obtain ⟨u, hu, hle, hcu⟩ := h c hc
  refine ⟨_, ?_, hcu⟩
  exact (codeFundamental hu (anySec σ) rfl Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)).mono
    le_rfl hle

/-! ## Codes with positive bound atoms -/

private abbrev divPair {n : Nat} (t : Code n) : PairData :=
  probePair (extendAssign (divAssign n)) t

private theorem divPair_rel {n : Nat} (σ : Fin n → Behavior) :
    ∀ (pol : Bool) (t : Code n), Code.BoundAt pol t →
      if pol then ∀ y y', y ≤ y' →
          RelWith (anySec σ) t (app (divPair t).1 y) (app (divPair t).1 y')
      else ∀ u v, RelWith (anySec σ) t u v → app (divPair t).2 u ≤ app (divPair t).2 v
  | true, .atom none, _ => by
    intro y y' h
    left
    change app (Algebra.denote .identity) y ≤ app (Algebra.denote .identity)
      (app (Algebra.denote .identity) y')
    rw [Behavior.identity_apply, Behavior.identity_apply, Behavior.identity_apply]
    exact h
  | false, .atom none, _ => by
    intro u v h
    change app (Algebra.denote .identity) u ≤ app (Algebra.denote .identity) v
    rcases h with h | h
    · rw [Behavior.identity_apply, Behavior.identity_apply]
      change u ≤ app (Algebra.denote .identity) v at h
      rwa [Behavior.identity_apply] at h
    · rw [Behavior.identity_apply v, h]
      exact _root_.le_top
  | true, .atom (some i), _ => by
    intro y y' h
    change app div y ≤ app (σ i) (app div y') ∨ app div y' = TOP
    rcases div_range y' with h' | h'
    · left
      rw [le_antisymm ((app_mono le_rfl h).trans_eq h') _root_.bot_le]
      exact _root_.bot_le
    · exact Or.inr h'
  | false, .atom (some i), h => by cases h
  | true, .arrow a b, ⟨ha, hb⟩ => by
    have iha := divPair_rel σ false a ha
    have ihb := divPair_rel σ true b hb
    simp only [ite_true, Bool.false_eq_true, ite_false] at iha ihb ⊢
    intro f f' hf u v huv
    rw [probe_retract_at, probe_retract_at]
    exact ihb _ _ (app_mono hf (iha u v huv))
  | false, .arrow a b, ⟨ha, hb⟩ => by
    have iha := divPair_rel σ true a ha
    have ihb := divPair_rel σ false b hb
    simp only [ite_true, Bool.false_eq_true, ite_false] at iha ihb ⊢
    intro u v huv
    apply Algebra.le_of_app_le
    intro z
    change app (app (divPair (.arrow a b)).2 u) z ≤ app (app (divPair (.arrow a b)).2 v) z
    rw [probe_section_at, probe_section_at]
    exact ihb _ _ (huv _ _ (iha z z le_rfl))

/-- At a code whose bound atoms occur only positively, every fixed point
is self-related. -/
theorem selfRel_of_boundAt {n : Nat} {t : Code n} (ht : Code.BoundAt true t) {x : Behavior}
    (hx : app (codeRaw t) x = x) : SelfRel t x := by
  intro σ
  have h := divPair_rel σ true t ht
  simp only [ite_true] at h
  rw [← hx, codeRaw_eq_div_instance t ht]
  exact h x x le_rfl

/-! ## The application rule -/

/-- Codes whose fixed points are known to be self-related. -/
def Code.SelfRelClass {n : Nat} (t : Code n) : Prop := Code.Positive t ∨ Code.BoundAt true t

theorem selfRel_of_fixed {n : Nat} {t : Code n} (ht : Code.SelfRelClass t) {x : Behavior}
    (hx : app (codeRaw t) x = x) : SelfRel t x := by
  rcases ht with ht | ht
  · exact selfRel_of_typedCover ((codeRaw_fixed_iff t ht x).mp hx)
  · exact selfRel_of_boundAt ht hx

/-- Application rule whenever `a -> b` and `a` are positive or have only
positive bound atoms, with `any` at either polarity. -/
theorem codeRaw_fixed_app_of_selfRel {n : Nat} {a b : Code n}
    (hab : Code.SelfRelClass (.arrow a b)) (ha : Code.SelfRelClass a) {f x : Behavior}
    (hf : app (codeRaw (.arrow a b)) f = f) (hx : app (codeRaw a) x = x) :
    app (codeRaw b) (app f x) = app f x :=
  ((selfRel_of_fixed hab hf).app (selfRel_of_fixed ha hx)).fixed

/-- The application rule at `((a -> any) -> a) -> a -> a`: the domain has a
negative `any`, and the bound atom occurs at both polarities. -/
theorem negAnyArg_app_fixed {f x : Behavior}
    (hf : app (codeRaw (.arrow negAnyCode endoCode)) f = f)
    (hx : app (codeRaw negAnyCode) x = x) :
    app (codeRaw endoCode) (app f x) = app f x :=
  codeRaw_fixed_app_of_selfRel (Or.inl (by simp [Code.Positive, Code.AnyAt, negAnyCode,
    endoCode])) (Or.inr negAnyCode_boundAt) hf hx

/-! ## Galois pairs -/

/-- At an assignment of Galois connections, every instance pair is a Galois
connection. -/
theorem probePair_galois {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, GaloisConnection (app (ρ i).1) (app (ρ i).2)) (t : Code n) :
    GaloisConnection (app (probePair (extendAssign ρ) t).1)
      (app (probePair (extendAssign ρ) t).2) := by
  induction t with
  | atom o =>
    cases o with
    | none => exact identity_galois
    | some i => exact hρ i
  | arrow a b ha hb =>
    intro f g
    constructor
    · intro h
      apply Algebra.le_of_app_le
      intro x
      change app f x ≤ app (app (probePair (extendAssign ρ) (.arrow a b)).2 g) x
      rw [probe_section_at]
      apply (hb _ _).mp
      have h1 := app_mono h (le_refl (app (probePair (extendAssign ρ) a).1 x))
      rw [probe_retract_at] at h1
      refine le_trans ?_ h1
      exact app_mono le_rfl (app_mono le_rfl ((ha _ _).mp le_rfl))
    · intro h
      apply Algebra.le_of_app_le
      intro x
      change app (app (probePair (extendAssign ρ) (.arrow a b)).1 f) x ≤ app g x
      rw [probe_retract_at]
      apply (hb _ _).mpr
      have h1 := app_mono h (le_refl (app (probePair (extendAssign ρ) a).2 x))
      rw [probe_section_at] at h1
      refine h1.trans ?_
      exact app_mono le_rfl (app_mono le_rfl ((ha _ _).mpr le_rfl))

/-- At a Galois assignment the relation is the graph of the retraction. -/
theorem rel_galois_iff {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, GaloisConnection (app (ρ i).1) (app (ρ i).2)) (t : Code n) (u v : Behavior) :
    RelWith (anySec fun i => (ρ i).2) t u v ↔ app (probePair (extendAssign ρ) t).1 u ≤ v := by
  rw [← sec_extendAssign]
  induction t generalizing u v with
  | atom o =>
    have hg := probePair_galois hρ (.atom o)
    constructor
    · rintro (h | h)
      · exact (hg _ _).mpr h
      · rw [h]; exact _root_.le_top
    · intro h
      exact Or.inl ((hg _ _).mp h)
  | arrow a b ha hb =>
    have hga := probePair_galois hρ a
    constructor
    · intro h
      apply Algebra.le_of_app_le
      intro x
      change app (app (probePair (extendAssign ρ) (.arrow a b)).1 u) x ≤ app v x
      rw [probe_retract_at]
      exact (hb _ _).mp (h _ _ ((ha _ _).mpr ((hga _ _).mpr le_rfl)))
    · intro h x y hxy
      apply (hb _ _).mpr
      have h1 := app_mono h (le_refl y)
      rw [probe_retract_at] at h1
      exact (app_mono le_rfl (app_mono le_rfl ((hga _ _).mp ((ha _ _).mp hxy)))).trans h1

/-- Every fixed point of every code is related to itself at the sections
of every Galois assignment. -/
theorem rel_of_fixed_galois {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, GaloisConnection (app (ρ i).1) (app (ρ i).2)) (t : Code n) {x : Behavior}
    (hx : app (codeRaw t) x = x) : RelWith (anySec fun i => (ρ i).2) t x x := by
  apply (rel_galois_iff hρ t x x).mpr
  have h := transport_le_codeRaw t (fun i => galois_admissible (hρ i)) x
  rwa [hx] at h

/-- For every code, the instance at `b` of a Galois assignment sends `f x`
below `f x`, for fixed points `f` at `a -> b` and `x` at `a`. -/
theorem codeRaw_app_galois_le {n : Nat} {a b : Code n} {ρ : Fin n → PairData}
    (hρ : ∀ i, GaloisConnection (app (ρ i).1) (app (ρ i).2)) {f x : Behavior}
    (hf : app (codeRaw (.arrow a b)) f = f) (hx : app (codeRaw a) x = x) :
    app (probePair (extendAssign ρ) b).1 (app f x) ≤ app f x :=
  (rel_galois_iff hρ b _ _).mp
    (rel_of_fixed_galois hρ (.arrow a b) hf x x (rel_of_fixed_galois hρ a hx))

end Hstar.Hereditary
