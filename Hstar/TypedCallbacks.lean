module

public import Hstar.ExactCallbacks
public import Hstar.TypeClashes
import Hstar.ExactStrictness

/-!
# Reconstruction of simply typed callbacks

The abstract atom is the section's codomain; the concrete atom is its
domain. A logical relation compares an arbitrary admissible source pair
with the single exact generated pair (push,pull). It preserves nonbottom
observations at every simple type, including higher-order result types.
This does not assert that every successful callback has such a typing.
-/

@[expose] public section

namespace Hstar

inductive LambdaKappa.HasType {α : Type} :
    {n : Nat} → (Fin n → ProbeType α) → LambdaKappa n → ProbeType α → Prop where
  | var {n : Nat} (Γ : Fin n → ProbeType α) (v : Fin n) : HasType Γ (.var v) (Γ v)
  | bot {n : Nat} (Γ : Fin n → ProbeType α) (a : ProbeType α) : HasType Γ .bot a
  | top {n : Nat} (Γ : Fin n → ProbeType α) (a : ProbeType α) : HasType Γ .top a
  | app {n : Nat} {Γ : Fin n → ProbeType α} {f x : LambdaKappa n} {a b : ProbeType α} :
      HasType Γ f (.arrow a b) → HasType Γ x a → HasType Γ (.app f x) b
  | join {n : Nat} {Γ : Fin n → ProbeType α} {x y : LambdaKappa n} {a : ProbeType α} :
      HasType Γ x a → HasType Γ y a → HasType Γ (.join x y) a
  | lam {n : Nat} {Γ : Fin n → ProbeType α} {body : LambdaKappa (n + 1)} {a b : ProbeType α} :
      HasType (Fin.cases a Γ) body b → HasType Γ (.lam body) (.arrow a b)
  | kon {n : Nat} {Γ : Fin n → ProbeType α} {body : LambdaKappa n} {a b : ProbeType α} :
      HasType Γ body b → HasType Γ (.kon body) (.arrow a b)

namespace Observation.Behavior

/-- False is the concrete atom, true the abstract atom. The bottom and top
alternatives permit discarded source branches and the pull guard. -/
def PairRel (sec : Behavior) : ProbeType Bool → Behavior → Behavior → Prop
  | .atom false, x, y => x ≤ y
  | .atom true, x, y => x = ⊥ ∨ y = ⊤ ∨ ∃ z, x ≤ app sec z ∧ app pull z ≤ y
  | .arrow a b, f, g => ∀ x y, PairRel sec a x y → PairRel sec b (app f x) (app g y)

theorem PairRel.bot (sec : Behavior) (a : ProbeType Bool) (y : Behavior) : PairRel sec a ⊥ y := by
  induction a generalizing y with
  | atom i => cases i with
    | false => exact _root_.bot_le
    | true => exact Or.inl rfl
  | arrow a b _ hb =>
    intro x z _
    rw [bot_apply]
    exact hb _

theorem PairRel.top (sec : Behavior) (a : ProbeType Bool) (x : Behavior) : PairRel sec a x ⊤ := by
  induction a generalizing x with
  | atom i => cases i with
    | false => exact _root_.le_top
    | true => exact Or.inr (Or.inl rfl)
  | arrow a b _ hb =>
    intro y z _
    rw [top_apply]
    exact hb _

theorem PairRel.mono {sec : Behavior} {a : ProbeType Bool} {x y x' y' : Behavior}
    (h : PairRel sec a x y) (hx : x' ≤ x) (hy : y ≤ y') : PairRel sec a x' y' := by
  induction a generalizing x y x' y' with
  | atom i => cases i with
    | false => exact hx.trans (h.trans hy)
    | true =>
      rcases h with hb | ht | ⟨z, hz, hp⟩
      · exact Or.inl ((hx.trans_eq hb).antisymm _root_.bot_le)
      · exact Or.inr (Or.inl ((_root_.le_top).antisymm (ht ▸ hy)))
      · exact Or.inr (Or.inr ⟨z, hx.trans hz, hp.trans hy⟩)
  | arrow a b _ hb =>
    intro u v huv
    exact hb (h u v huv) (app_mono hx le_rfl) (app_mono hy le_rfl)

theorem PairRel.join {sec : Behavior} {a : ProbeType Bool} {x y u v : Behavior}
    (hx : PairRel sec a x u) (hy : PairRel sec a y v) : PairRel sec a (x ⊔ y) (u ⊔ v) := by
  induction a generalizing x y u v with
  | atom i => cases i with
    | false => exact sup_le_sup hx hy
    | true =>
      rcases hx with hb | ht | ⟨z, hz, hp⟩
      · subst x
        rw [bot_sup_eq]
        exact hy.mono le_rfl le_sup_right
      · subst u
        rw [top_sup_eq]
        exact PairRel.top _ _ _
      · rcases hy with hb | ht | ⟨w, hw, hq⟩
        · subst y
          rw [sup_bot_eq]
          exact PairRel.mono (a := .atom true) (Or.inr (Or.inr ⟨z, hz, hp⟩)) le_rfl le_sup_left
        · subst v
          rw [sup_top_eq]
          exact PairRel.top _ _ _
        · refine Or.inr (Or.inr ⟨z ⊔ w, ?_, ?_⟩)
          · exact sup_le (hz.trans (app_mono le_rfl le_sup_left))
              (hw.trans (app_mono le_rfl le_sup_right))
          · rw [push_pull_generated.preservesJoin.2]
            exact sup_le_sup hp hq
  | arrow a b _ hb =>
    intro z w hzw
    rw [sup_app, sup_app]
    exact hb (hx z w hzw) (hy z w hzw)

theorem PairRel.ne_bot {sec : Behavior} {a : ProbeType Bool} {x y : Behavior}
    (h : PairRel sec a x y) (hx : x ≠ ⊥) : y ≠ ⊥ := by
  induction a generalizing x y with
  | atom i => cases i with
    | false =>
      intro hy
      exact hx ((h.trans_eq hy).antisymm _root_.bot_le)
    | true =>
      rcases h with hb | ht | ⟨z, _, hz⟩
      · exact False.elim (hx hb)
      · exact ht ▸ _root_.top_ne_bot
      · intro hy
        exact pull_ne_bot z ((hz.trans_eq hy).antisymm _root_.bot_le)
  | arrow a b _ hb =>
    have hh := hb (h ⊤ ⊤ (PairRel.top sec a ⊤)) (app_top_ne_bot hx)
    intro hy
    exact hh (by rw [hy, bot_apply])

theorem PairRel.retraction {r sec : Behavior} (hadm : Algebra.Admissible r sec) :
    PairRel sec (.arrow (.atom true) (.atom false)) r push := by
  intro x y hxy
  change app r x ≤ app push y
  rcases hxy with hb | ht | ⟨z, hz, hp⟩
  · subst x
    rw [admissible_strict hadm]
    exact _root_.bot_le
  · subst y
    rw [push_apply, top_apply]
    exact _root_.le_top
  · have hc : app push (app pull z) = z := by
      have hh := congrArg (fun f : Behavior => app f z) push_pull_pair
      simpa only [comp_apply, identity_apply] using hh
    exact ((app_mono le_rfl hz).trans ((Algebra.admissible_iff r sec).mp hadm z)).trans
      (hc ▸ app_mono le_rfl hp)

theorem PairRel.section (sec : Behavior) :
    PairRel sec (.arrow (.atom false) (.atom true)) sec pull := by
  intro x y hxy
  exact Or.inr (Or.inr ⟨x, le_rfl, app_mono le_rfl hxy⟩)

theorem typed_pairRel {n : Nat} {Γ : Fin n → ProbeType Bool}
    {t : LambdaKappa n} {a : ProbeType Bool} (h : t.HasType Γ a) (sec : Behavior)
    (env env' : Fin n → Behavior) (he : ∀ i, PairRel sec (Γ i) (env i) (env' i)) :
    PairRel sec a (t.denote env) (t.denote env') := by
  induction h with
  | var Γ v => exact he v
  | bot Γ a =>
    change PairRel sec a (Algebra.denote .bottom) _
    rw [denote_bottom]
    exact PairRel.bot sec a _
  | top Γ a =>
    change PairRel sec a _ (Algebra.denote .top)
    rw [denote_top]
    exact PairRel.top sec a _
  | app hf hx ihf ihx => exact (ihf env env' he) _ _ (ihx env env' he)
  | join hx hy ihx ihy =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join]
    exact (ihx env env' he).join (ihy env env' he)
  | lam hb ih =>
    intro x y hxy
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    apply ih (Fin.cases x env) (Fin.cases y env')
    intro i
    exact Fin.cases hxy (fun j => he j) i
  | kon hb ih =>
    intro x y _
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact ih env env' he

def callbackTypes : Fin 2 → ProbeType Bool :=
  Fin.cases (.arrow (.atom false) (.atom true))
    (Fin.cases (.arrow (.atom true) (.atom false)) Fin.elim0)

/-- Every simply typed callback has one fixed exact generated witness. -/
theorem typed_callback_push_pull {t : LambdaKappa 2} {a : ProbeType Bool}
    (ht : t.HasType callbackTypes a) {r sec : Behavior} (hadm : Algebra.Admissible r sec)
    (hobs : t.denote (pairEnv r sec) ≠ ⊥) : t.denote (pairEnv push pull) ≠ ⊥ := by
  apply PairRel.ne_bot (typed_pairRel ht sec (pairEnv r sec) (pairEnv push pull) ?_) hobs
  intro i
  refine Fin.cases (PairRel.section sec) (fun j => ?_) i
  exact Fin.cases (PairRel.retraction hadm) (fun k => Fin.elim0 k) j

theorem exactMayCovered_typed {t : LambdaKappa 2} {a : ProbeType Bool}
    (ht : t.HasType callbackTypes a) : ExactMayCovered (fun r sec => t.denote (pairEnv r sec)) := by
  intro r sec hadm hobs
  exact ⟨(push, pull), push_pull_generated, push_pull_pair, typed_callback_push_pull ht hadm hobs⟩

end Observation.Behavior
end Hstar
