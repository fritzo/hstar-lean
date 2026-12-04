module

public import Hstar.Hereditary.Codes
import Hstar.StrictPairCompleteness
import Hstar.AdjointPairs
import Hstar.ExactDensity

/-!
# First facts about negative payloads

Every admissible retraction lies below DIV, and `(DIV, BOT)` is admissible.
So at a code whose bound atoms occur only positively, the code cast is the
single instance at `(DIV, BOT)`, whatever the polarity of `any`. In
particular the cast at a bare atom is DIV (`codeRaw_var`).

A value of type `any` received from the context can be examined by a
convergence test:

* at `(a -> any) -> a`, `fun h => h TOP` casts to `fun h => DIV (h TOP)`;
* at `(a -> any) -> a -> a`, `fun h y => h y` casts to
  `fun h y => DIV (h y)`. The lower bound uses exact generated pairs
  approximating `(DIV, BOT)` (`div_le_of_exact_retracts`).

It can also hand the term's own data back. At `(a -> any) -> a -> a`,
`fun h y => h y y` at `h = K I` casts to `y`
(`codeRaw_mixCode_applyArgTwice_ki`). Its instances are
`r (h (r (s y)) (s y))`: the value `h (r (s y))` is retracted at the type
`a -> a` of its use. So a readback cannot treat arguments handed to a
value of type `any` as payloads and test the result for convergence.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)

/-- Every admissible retraction lies below DIV. -/
theorem retract_le_div {r s : Behavior} (h : Algebra.Admissible r s) (x : Behavior) :
    app r x ≤ app div x := by
  by_cases hx : x = ⊥
  · subst hx
    have h1 := (Algebra.admissible_iff r s).mp h ⊥
    rw [div_bot]
    exact (app_mono le_rfl _root_.bot_le).trans h1
  · rw [div_eq_top_of_ne_bot hx]
    exact _root_.le_top

/-- `(DIV, BOT)` is admissible. -/
theorem admissible_div_bot : Algebra.Admissible div (⊥ : Behavior) := by
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app div (app ⊥ x) ≤ x
  rw [bot_apply, div_bot]
  exact _root_.bot_le

/-- The assignment of `(DIV, BOT)` to every bound atom. -/
abbrev divAssign (n : Nat) : Fin n → PairData := fun _ => (div, ⊥)

namespace Code

/-- `BoundAt pol t` says that the bound atoms `some i` occur in `t` only at
positions of polarity `pol` (true is positive). -/
def BoundAt {n : Nat} : Bool → Code n → Prop
  | _, .atom none => True
  | pol, .atom (some _) => pol = true
  | pol, .arrow a b => BoundAt (!pol) a ∧ BoundAt pol b

end Code

private theorem arrow_le {a a' b b' : Behavior} (ha : a ≤ a') (hb : b ≤ b') :
    TypeConstruction.arrow a b ≤ TypeConstruction.arrow a' b' := by
  apply Algebra.le_of_app_le
  intro f
  apply Algebra.le_of_app_le
  intro x
  change app (app (TypeConstruction.arrow a b) f) x ≤ app (app (TypeConstruction.arrow a' b') f) x
  rw [TypeConstruction.arrow_apply, TypeConstruction.arrow_apply]
  exact app_mono hb (app_mono le_rfl (app_mono ha le_rfl))

private theorem probePair_arrow {n : Nat} (ρ : Option (Fin n) → PairData) (a b : Code n) :
    (probePair ρ (.arrow a b)).1 =
        TypeConstruction.arrow (probePair ρ a).2 (probePair ρ b).1 ∧
      (probePair ρ (.arrow a b)).2 =
        TypeConstruction.arrow (probePair ρ a).1 (probePair ρ b).2 := by
  constructor <;> apply ext <;> intro f <;> apply ext <;> intro x
  · rw [TypeConstruction.arrow_apply, probe_retract_at]
  · rw [TypeConstruction.arrow_apply, probe_section_at]

/-- At bound atoms of one polarity, every admissible instance lies below the
instance at `(DIV, BOT)`: the retraction at positive codes, the section at
negative codes. -/
theorem probePair_le_div {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) :
    ∀ (pol : Bool) (t : Code n), Code.BoundAt pol t →
      (if pol then (probePair (extendAssign ρ) t).1 else (probePair (extendAssign ρ) t).2) ≤
        (if pol then (probePair (extendAssign (divAssign n)) t).1
          else (probePair (extendAssign (divAssign n)) t).2)
  | pol, .atom none, _ => by cases pol <;> exact le_rfl
  | pol, .atom (some i), h => by
    cases pol
    · cases h
    · exact Algebra.le_of_app_le (retract_le_div (hρ i))
  | pol, .arrow a b, ⟨ha, hb⟩ => by
    have iha := probePair_le_div hρ (!pol) a ha
    have ihb := probePair_le_div hρ pol b hb
    cases pol
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at iha ihb ⊢
      rw [(probePair_arrow _ a b).2, (probePair_arrow _ a b).2]
      exact arrow_le iha ihb
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at iha ihb ⊢
      rw [(probePair_arrow _ a b).1, (probePair_arrow _ a b).1]
      exact arrow_le iha ihb

/-- At a code whose bound atoms occur only positively, the code cast is the
single instance at `(DIV, BOT)`, for either polarity of `any`. -/
theorem codeRaw_eq_div_instance {n : Nat} (t : Code n) (ht : Code.BoundAt true t) :
    codeRaw t = (probePair (extendAssign (divAssign n)) t).1 := by
  apply ext
  intro f
  apply le_antisymm
  · apply (codeRaw_head_le_iff t f _ []).mpr
    intro ρ hρ
    exact app_mono (probePair_le_div hρ true t ht) le_rfl
  · exact transport_le_codeRaw t (fun _ => admissible_div_bot) f

/-- The cast at a bare bound atom is DIV. -/
theorem codeRaw_var {n : Nat} (i : Fin n) : codeRaw (Code.var i) = div :=
  codeRaw_eq_div_instance (Code.var i) rfl

/-! ## The code `(a -> any) -> a` -/

/-- `(a -> any) -> a`: the payload type occurs negatively. -/
def negAnyCode : Code 1 := .arrow (.arrow (Code.var 0) Code.any) (Code.var 0)

theorem negAnyCode_not_positive : ¬ Code.Positive negAnyCode := by
  simp [Code.Positive, Code.AnyAt, negAnyCode]

theorem negAnyCode_boundAt : Code.BoundAt true negAnyCode := by
  simp [Code.BoundAt, negAnyCode]

/-- The cast at `(a -> any) -> a`. -/
theorem codeRaw_negAnyCode_apply (f h : Behavior) :
    app (app (codeRaw negAnyCode) f) h =
      app div (app f (app (TypeConstruction.arrow div (Algebra.denote .identity)) h)) := by
  rw [codeRaw_eq_div_instance negAnyCode negAnyCode_boundAt, negAnyCode, probe_retract_at,
    (probePair_arrow _ (Code.var 0) Code.any).2]
  rfl

/-- `fun h => h TOP`. -/
def applyTop : LambdaKappa 0 := .lam (.app (.var 0) .top)

/-- At `(a -> any) -> a` the misuse `fun h => h TOP` of a value of type
`any` at type `a` becomes the convergence test `fun h => DIV (h TOP)`. -/
theorem codeRaw_negAnyCode_applyTop (h : Behavior) :
    app (app (codeRaw negAnyCode) (applyTop.denote Fin.elim0)) h = app div (app h TOP) := by
  rw [codeRaw_negAnyCode_apply, applyTop, LambdaKappa.denote_lam_apply]
  change app div (app (app (TypeConstruction.arrow div (Algebra.denote .identity)) h)
    (Algebra.denote .top)) = _
  rw [denote_top, TypeConstruction.arrow_apply, div_top, Behavior.identity_apply]

/-! ## Exact retractions approximate DIV -/

/-- DIV lies below the join of the exact generated retractions: if every
exact generated retraction sends `z` below `w`, then so does DIV. -/
theorem div_le_of_exact_retracts (z w : Behavior)
    (h : ∀ p : PairData, GeneratedPair p → Algebra.comp p.1 p.2 = Algebra.denote .identity →
      app p.1 z ≤ w) : app div z ≤ w := by
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨k, hk⟩ := c.represent
  let G : Behavior := Algebra.comp (Algebra.denote .k) (evalAt z)
  have hG (r s : Behavior) : app (app G r) s = app r z := by
    change app (app (Algebra.comp (Algebra.denote .k) (evalAt z)) r) s = _
    rw [Observation.Behavior.comp_apply, evalAt_apply, k_apply]
  let g := Algebra.comp k (evalAt G)
  have hg (r s : Behavior) : app g (Algebra.pair r s) = c.act (app r z) := by
    change app (Algebra.comp k (evalAt G)) (Algebra.pair r s) = _
    rw [Observation.Behavior.comp_apply, evalAt_apply, Observation.Behavior.pair_apply, hG, hk]
  have hn : app g (Algebra.pair div ⊥) ≠ ⊥ := by rwa [hg]
  obtain ⟨p, hp, he, hn⟩ := strictness_generated.exactDense g hn
  rw [hg] at hn
  intro hz
  exact hn (((c.act_mono (h p hp he)).trans_eq hz).antisymm _root_.bot_le)

/-! ## The code `(a -> any) -> a -> a` -/

/-- `(a -> any) -> a -> a`: the payload type occurs negatively and the bound
atom occurs at both polarities. -/
def mixCode : Code 1 := .arrow (.arrow (Code.var 0) Code.any) (.arrow (Code.var 0) (Code.var 0))

theorem mixCode_not_positive : ¬ Code.Positive mixCode := by
  simp [Code.Positive, Code.AnyAt, mixCode]

/-- `fun h y => h y`. -/
def applyArg : LambdaKappa 0 := .lam (.lam (.app (.var 1) (.var 0)))

private theorem mixCode_instance (r s h y : Behavior) :
    app (app (app (probePair (extendAssign (fun _ : Fin 1 => (r, s))) mixCode).1
      (applyArg.denote Fin.elim0)) h) y = app r (app h (app r (app s y))) := by
  rw [mixCode, probe_retract_at, probe_retract_at, applyArg, LambdaKappa.denote_lam_apply]
  rw [LambdaKappa.denote_lam_apply]
  change app r (app (app (probePair _ (.arrow (Code.var 0) Code.any)).2 h) (app s y)) = _
  rw [probe_section_at]
  change app r (app (Algebra.denote .identity) (app h (app r (app s y)))) = _
  rw [Behavior.identity_apply]

/-- At `(a -> any) -> a -> a`, the term `fun h y => h y` uses the value
`h y` of type `any` at type `a`. Its cast is the convergence test
`fun h y => DIV (h y)`. -/
theorem codeRaw_mixCode_applyArg (h y : Behavior) :
    app (app (app (codeRaw mixCode) (applyArg.denote Fin.elim0)) h) y = app div (app h y) := by
  apply le_antisymm
  · apply (codeRaw_head_le_iff mixCode _ _ [h, y]).mpr
    intro ρ hρ
    have he : ρ = fun _ => ((ρ 0).1, (ρ 0).2) := funext (fun i => by rw [Subsingleton.elim i 0])
    rw [he]
    simp only [applyList]
    rw [mixCode_instance]
    have hrs := (Algebra.admissible_iff _ _).mp (hρ 0) y
    exact (retract_le_div (hρ 0) _).trans (app_mono le_rfl (app_mono le_rfl hrs))
  · apply div_le_of_exact_retracts
    intro p _ hpe
    have hrs : app p.1 (app p.2 y) = y := by
      have := congrArg (fun f : Behavior => app f y) hpe
      simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using this
    have hinst := (codeRaw_head_le_iff mixCode (applyArg.denote Fin.elim0) _ [h, y]).mp le_rfl
      (fun _ => p) (fun _ => ?_)
    · simp only [applyList] at hinst
      have he : (fun _ : Fin 1 => p) = fun _ => (p.1, p.2) := rfl
      rw [he, mixCode_instance, hrs] at hinst
      exact hinst
    · exact (Algebra.admissible_iff _ _).mpr (fun x => by
        have := congrArg (fun f : Behavior => app f x) hpe
        simp only [Observation.Behavior.comp_apply, Behavior.identity_apply] at this
        exact this.le)

/-- `fun h y => h y y`: the extra argument `y` is handed to the value `h y`
of type `any`. -/
def applyArgTwice : LambdaKappa 0 := .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))

private theorem mixCode_instance_twice (r s h y : Behavior) :
    app (app (app (probePair (extendAssign (fun _ : Fin 1 => (r, s))) mixCode).1
      (applyArgTwice.denote Fin.elim0)) h) y = app r (app (app h (app r (app s y))) (app s y)) := by
  rw [mixCode, probe_retract_at, probe_retract_at, applyArgTwice, LambdaKappa.denote_lam_apply,
    LambdaKappa.denote_lam_apply]
  change app r (app (app (app (probePair _ (.arrow (Code.var 0) Code.any)).2 h) (app s y))
    (app s y)) = _
  rw [probe_section_at]
  change app r (app (app (Algebra.denote .identity) (app h (app r (app s y)))) (app s y)) = _
  rw [Behavior.identity_apply]

/-- A value of type `any` can hand the term's own data back. At
`(a -> any) -> a -> a` with `h = K I`, the cast of `fun h y => h y y`
returns `y` itself. So for `y = I` its output is neither BOT nor TOP: the
cast does not reduce this use of `h y` to a convergence test, and filling
the extra argument with TOP (as for a positive payload) would give TOP at
`y = BOT`, where the cast gives BOT. -/
theorem codeRaw_mixCode_applyArgTwice_ki (y : Behavior) :
    app (app (app (codeRaw mixCode) (applyArgTwice.denote Fin.elim0))
      (app (Algebra.denote .k) (Algebra.denote .identity))) y = y := by
  have hki (a b : Behavior) :
      app (app (app (Algebra.denote .k) (Algebra.denote .identity)) a) b = b := by
    rw [k_apply, Behavior.identity_apply]
  apply le_antisymm
  · apply (codeRaw_head_le_iff mixCode _ _ [_, y]).mpr
    intro ρ hρ
    have he : ρ = fun _ => ((ρ 0).1, (ρ 0).2) := funext (fun i => by rw [Subsingleton.elim i 0])
    rw [he]
    simp only [applyList]
    rw [mixCode_instance_twice, hki]
    exact (Algebra.admissible_iff _ _).mp (hρ 0) y
  · have h := app_mono (app_mono (codeRaw_extensive mixCode (applyArgTwice.denote Fin.elim0))
      (le_refl (app (Algebra.denote .k) (Algebra.denote .identity)))) (le_refl y)
    refine le_trans ?_ h
    rw [applyArgTwice, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    change y ≤ app (app (app (Algebra.denote .k) (Algebra.denote .identity)) y) y
    rw [hki]

end Hstar.Hereditary
