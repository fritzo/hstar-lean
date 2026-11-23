module

public import Hstar.Maybe

/-!
# Barendregt numerals, successor and predecessor

The finite diagonal fixed point ties NUM and SUCC together. A separate
leastness theorem identifies NUM with the theory's fixed point when its
resulting SUCC is held fixed, so the mutual knot does not replace FIX by
an arbitrary solution of its unfolding equation.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def numGuard : Term := Expr.closeFin
  ((.app (.app (.const .j) (.app (.const .inr) (.var 0)))
    (.app (.app (.var 0) (.const .bottom)) (.const .bottom)) : Expr (Fin 1)).bindFin)

/-- λs t n. n K (s ∘ t). -/
def numBranch : Term := Expr.closeFin
  ((.app (.app (.var 0) (.const .k)) (.app (.app (.const .b) (.var 2)) (.var 1)) :
    Expr (Fin 3)).bindFin.bindFin.bindFin)

def numBody : Term := Expr.closeFin
  ((.app (.app (.const .intersection) (.const .maybeCast))
    (.app (.app (.const .numBranch) (.var 1)) (.var 0)) : Expr (Fin 2)).bindFin.bindFin)

def numStep : Term := Expr.closeFin
  ((.app (.app (.const .numBody) (.app (.app (.const .b) (.const .numGuard)) (.var 0)))
    (.var 0) : Expr (Fin 1)).bindFin)

def numCast : Term := .app .leastFixedPoint .numStep

def numSucc : Term := .comp .numGuard .numCast

def numPayload : Term := Expr.closeFin
  ((.app (.app (.var 0) (.const .top)) (.const .identity) : Expr (Fin 1)).bindFin)

def numPred : Term := .comp .numPayload .numCast

def numInfinity : Term := .app .leastFixedPoint .numSucc

end Hstar.Term

namespace Hstar.Observation.Behavior

def numGuard : Behavior := Algebra.denote .numGuard

def numBranch (s t : Behavior) : Behavior := app (app (Algebra.denote .numBranch) s) t

def numBody (s t : Behavior) : Behavior := intersection maybeCast (numBranch s t)

def numCast : Behavior := Algebra.denote .numCast

def numSucc : Behavior := Algebra.denote .numSucc

def numPred : Behavior := Algebra.denote .numPred

def numInfinity : Behavior := Algebra.denote .numInfinity

theorem numGuard_apply (n : Behavior) :
    app numGuard n = inr n ⊔ app (app n ⊥) ⊥ := by
  simp only [numGuard, Term.numGuard, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, Algebra.j_apply, denote_bottom]
  rfl

theorem numBranch_apply (s t n : Behavior) :
    app (numBranch s t) n = app (app n (Algebra.denote .k)) (Algebra.comp s t) := by
  simp only [numBranch, Term.numBranch, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem numBody_apply (s t : Behavior) :
    app (app (Algebra.denote .numBody) s) t = numBody s t := by
  simp only [Term.numBody, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  exact intersection_apply _ _

theorem numStep_apply (t : Behavior) :
    app (Algebra.denote .numStep) t = numBody (Algebra.comp numGuard t) t := by
  simp only [Term.numStep, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  exact numBody_apply _ _

theorem numSucc_eq : numSucc = Algebra.comp numGuard numCast := rfl

theorem numSucc_apply (n : Behavior) : app numSucc n = app numGuard (app numCast n) :=
  comp_apply _ _ _

theorem numPred_apply (n : Behavior) :
    app numPred n = app (app (app numCast n) ⊤) (Algebra.denote .identity) := by
  change app (Algebra.comp (Algebra.denote .numPayload) numCast) n = _
  rw [comp_apply]
  simp only [Term.numPayload, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_top]
  rfl

theorem numCast_eq_fixed : numCast = fixed (Algebra.denote .numStep) :=
  leastFixedPoint_apply _

theorem numCast_unfold : numCast = numBody numSucc numCast := by
  calc
    numCast = app (Algebra.denote .numStep) numCast := by
      rw [numCast_eq_fixed]
      exact fixed_unfold _
    _ = _ := numStep_apply _

theorem numBody_mono_left {s s' : Behavior} (h : s ≤ s') (t : Behavior) : numBody s t ≤ numBody s' t := by
  rw [← numBody_apply, ← numBody_apply]
  exact app_mono (app_mono le_rfl h) le_rfl

/-- With the resulting SUCC held fixed, NUM is still the least fixed point
specified by the original FIX expression. -/
theorem numCast_eq_fixed_body : numCast = fixed (app (Algebra.denote .numBody) numSucc) := by
  let m := fixed (app (Algebra.denote .numBody) numSucc)
  have hm : m ≤ numCast := by
    apply fixed_le
    rw [numBody_apply]
    exact numCast_unfold.symm.le
  apply le_antisymm
  · rw [numCast_eq_fixed]
    apply fixed_le
    rw [numStep_apply]
    calc
      numBody (Algebra.comp numGuard m) m ≤ numBody numSucc m :=
        numBody_mono_left (Algebra.comp_mono le_rfl hm) m
      _ = m := (numBody_apply numSucc m).symm.trans (fixed_unfold _).symm
  · exact hm

theorem numCast_extensive (x : Behavior) : x ≤ app numCast x := by
  rw [numCast_unfold]
  exact intersection_extensive _ _ _

theorem numCast_idempotent (x : Behavior) : app numCast (app numCast x) = app numCast x := by
  rw [numCast_unfold]
  exact intersection_idempotent _ _ _

theorem closure_numCast : closure numCast = numCast := by
  conv_lhs => rw [numCast_unfold]
  rw [numBody, closure_intersection]
  exact numCast_unfold.symm

theorem numCast_bot : app numCast ⊥ = ⊥ := by
  rw [numCast_unfold, numBody, intersection_fixed_iff]
  refine ⟨maybeCast_bot.le, ?_⟩
  rw [numBranch_apply, bot_apply, bot_apply]

theorem numCast_k : app numCast (Algebra.denote .k) = Algebra.denote .k := by
  rw [numCast_unfold, numBody, intersection_fixed_iff]
  refine ⟨maybeCast_k.le, ?_⟩
  rw [numBranch_apply, k_apply]

theorem numCast_top : app numCast ⊤ = ⊤ :=
  _root_.le_top.antisymm (numCast_extensive ⊤)

theorem numSucc_top : app numSucc ⊤ = ⊤ := by
  rw [numSucc_apply, numCast_top, numGuard_apply, top_apply, top_apply, sup_top_eq]

theorem numSucc_bot : app numSucc ⊥ = inr ⊥ := by
  rw [numSucc_apply, numCast_bot, numGuard_apply, bot_apply, bot_apply, sup_bot_eq]

theorem numSucc_k : app numSucc (Algebra.denote .k) = inr (Algebra.denote .k) := by
  rw [numSucc_apply, numCast_k, numGuard_apply, k_apply, sup_bot_eq]

theorem numSucc_cast (x : Behavior) : app numSucc (app numCast x) = app numSucc x := by
  rw [numSucc_apply, numCast_idempotent, ← numSucc_apply]

theorem numCast_maybe_fixed (x : Behavior) : app maybeCast (app numCast x) = app numCast x := by
  have h := intersection_left maybeCast (numBranch numSucc numCast) x
  rw [← numBody, ← numCast_unfold] at h
  exact h.antisymm (maybeCast_extensive _)

/-- Only the error inhabitant of MAYBE observes two bottom handlers. -/
theorem numCast_error_or_strict (x : Behavior) :
    app numCast x = ⊤ ∨ app (app (app numCast x) ⊥) ⊥ = ⊥ := by
  rcases (maybeCast_fixed_iff _).mp (numCast_maybe_fixed x) with h | h | ⟨a, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (by rw [h, k_apply])
  · exact Or.inr (by rw [h, inr_apply, bot_apply])
  · exact Or.inr (by rw [h, bot_apply, bot_apply])

theorem numCast_inr_of_fixed {n : Behavior} (hn : app numCast n = n)
    (hs : app (app n ⊥) ⊥ = ⊥) : app numCast (inr n) = inr n := by
  have h := (intersection_fixed_iff maybeCast (numBranch numSucc numCast) (inr n)).mpr
    ⟨(maybeCast_inr n).le, by
      rw [numBranch_apply, inr_apply, comp_apply, hn, numSucc_apply, hn,
        numGuard_apply, hs, sup_bot_eq]⟩
  rwa [← numBody, ← numCast_unfold] at h

theorem numSucc_eq_inr_of_fixed {n : Behavior} (hn : app numCast n = n)
    (hs : app (app n ⊥) ⊥ = ⊥) : app numSucc n = inr n := by
  rw [numSucc_apply, hn, numGuard_apply, hs, sup_bot_eq]

/-- SUCC always returns a NUM inhabitant, including partial and error inputs. -/
theorem numCast_succ (x : Behavior) : app numCast (app numSucc x) = app numSucc x := by
  rcases numCast_error_or_strict x with ht | hs
  · have hsucc : app numSucc x = ⊤ := by
      rw [numSucc_apply, ht, numGuard_apply, top_apply, top_apply, sup_top_eq]
    rw [hsucc, numCast_top]
  · have hsucc : app numSucc x = inr (app numCast x) := by
      rw [numSucc_apply, numGuard_apply, hs, sup_bot_eq]
    rw [hsucc]
    exact numCast_inr_of_fixed (numCast_idempotent x) hs

theorem numPred_succ (x : Behavior) : app numPred (app numSucc x) = app numCast x := by
  rw [numPred_apply, numCast_succ, numSucc_apply, numGuard_apply]
  rcases numCast_error_or_strict x with ht | hs
  · rw [ht, top_apply, top_apply, sup_top_eq, top_apply, top_apply]
  · rw [hs, sup_bot_eq, inr_apply, identity_apply]

theorem numCast_eq_pred_succ : numCast = Algebra.comp numPred numSucc := by
  apply ext
  intro x
  rw [comp_apply, numPred_succ]

theorem numPred_top : app numPred ⊤ = ⊤ := by
  rw [numPred_apply, numCast_top, top_apply, top_apply]

theorem numPred_bot : app numPred ⊥ = ⊥ := by
  rw [numPred_apply, numCast_bot, bot_apply, bot_apply]

theorem numPred_k : app numPred (Algebra.denote .k) = ⊤ := by
  rw [numPred_apply, numCast_k, k_apply]

theorem numPred_succ_bot : app numPred (app numSucc ⊥) = ⊥ := by
  rw [numPred_succ, numCast_bot]

theorem numPred_succ_k : app numPred (app numSucc (Algebra.denote .k)) = Algebra.denote .k := by
  rw [numPred_succ, numCast_k]

theorem numInfinity_eq_fixed : numInfinity = fixed numSucc := by
  change app (Algebra.denote .leastFixedPoint) numSucc = _
  exact leastFixedPoint_apply _

theorem numInfinity_unfold : numInfinity = app numSucc numInfinity := by
  rw [numInfinity_eq_fixed]
  exact fixed_unfold _

theorem numCast_infinity : app numCast numInfinity = numInfinity := by
  calc
    app numCast numInfinity = app numCast (app numSucc numInfinity) :=
      congrArg (app numCast) numInfinity_unfold
    _ = app numSucc numInfinity := numCast_succ _
    _ = numInfinity := numInfinity_unfold.symm

/-- The theory's exact case split: the error case is included as SUCC (PRED TOP). -/
theorem numCast_range (x : Behavior) :
    x = ⊥ ∨ app numCast x = Algebra.denote .k ∨
      app numCast x = app numSucc (app numPred x) := by
  rcases (maybeCast_fixed_iff _).mp (numCast_maybe_fixed x) with ht | hk | ⟨a, ha⟩ | hb
  · exact Or.inr (Or.inr (by simp only [numPred_apply, ht, top_apply, numSucc_top]))
  · exact Or.inr (Or.inl hk)
  · have hd := intersection_right maybeCast (numBranch numSucc numCast) x
    rw [← numBody, ← numCast_unfold, numBranch_apply, ha, inr_apply, comp_apply, numSucc_cast] at hd
    have hl : inr (app numCast a) ≤ app numSucc a := by
      rw [numSucc_apply, numGuard_apply]
      exact le_sup_left
    have he := app_mono (app_mono (hl.trans hd) (le_refl (⊤ : Behavior)))
      (le_refl (Algebra.denote .identity : Behavior))
    simp only [inr_apply, identity_apply] at he
    have hn : app numCast a = a := he.antisymm (numCast_extensive a)
    have hs : app numSucc a = inr a := hd.antisymm (by simpa only [hn] using hl)
    have hp : app numPred x = a := by rw [numPred_apply, ha, inr_apply, identity_apply]
    exact Or.inr (Or.inr (by rw [ha, hp, hs]))
  · exact Or.inl (_root_.bot_le.antisymm' (hb ▸ numCast_extensive x))

theorem numCast_comp_le_iff (f g : Behavior) :
    Algebra.comp f numCast ≤ Algebra.comp g numCast ↔
      app f ⊥ ≤ app g ⊥ ∧ app f (Algebra.denote .k) ≤ app g (Algebra.denote .k) ∧
      Algebra.comp f numSucc ≤ Algebra.comp g numSucc := by
  rw [comp_le_iff_of_idempotent numCast f g numCast_idempotent]
  constructor
  · intro h
    refine ⟨h ⊥ numCast_bot, h _ numCast_k, ?_⟩
    apply Algebra.le_of_app_le
    intro x
    change app (Algebra.comp f numSucc) x ≤ app (Algebra.comp g numSucc) x
    simpa only [comp_apply] using h _ (numCast_succ x)
  · rintro ⟨hb, hk, hs⟩ x hx
    rcases numCast_range x with rfl | h | h
    · exact hb
    · rw [hx] at h
      rw [h]
      exact hk
    · rw [hx] at h
      have he := app_mono hs (le_refl (app numPred x))
      simp only [comp_apply] at he
      exact (congrArg (app f) h).le.trans (he.trans (congrArg (app g) h).symm.le)

end Hstar.Observation.Behavior
