module

public import Hstar.HeadExposure
public import Hstar.DefinableClosure
import Hstar.BohmStrictness
import Hstar.GenericHeadTests
import Hstar.HeadReadback
import Hstar.StrictPairCompleteness

/-! # Conjunction contexts exist exactly for uniformly killable classes

A binary context splits convergence on two classes containing divergence if
and only if one class has a uniform finite all-bottom killing bound. The
sufficiency witness is explicit finite syntax built from S, K, J and
application. All statements concern concrete observation behaviors.
-/

@[expose] public section

namespace Hstar.Term

/-- Finite syntax for λs₁ s₂. s₂ (DIV s₁) … (DIV s₁), with n copies.
DIV sends divergence to divergence and every convergent input to TOP. -/
def conjunctionSplitter (n : Nat) : Term :=
  let test : Expr (Option (Option Empty)) := .app (.const .div) (.var (some none))
  ((List.replicate n test).foldl Expr.app (.var none)).abstract.abstract.close

end Hstar.Term

namespace Hstar.Observation.Behavior

/-- Convergence of the context is exactly convergence of both inputs. -/
def Splits (c : Behavior) (X₁ X₂ : Set Behavior) : Prop :=
  ∀ s₁ ∈ X₁, ∀ s₂ ∈ X₂,
    app (app c s₁) s₂ ≠ ⊥ ↔ s₁ ≠ ⊥ ∧ s₂ ≠ ⊥

/-- One finite number of divergence arguments kills every class member. -/
def UniformlyKillable (X : Set Behavior) : Prop :=
  ∃ n, ∀ s ∈ X, applyList s (List.replicate n ⊥) = ⊥

/-- The concrete behavior of the explicitly compiled splitter. -/
def conjunctionSplitter (n : Nat) : Behavior := Algebra.denote (.conjunctionSplitter n)

theorem conjunctionSplitter_apply (n : Nat) (s₁ s₂ : Behavior) :
    app (app (conjunctionSplitter n) s₁) s₂ =
      applyList s₂ (List.replicate n (app div s₁)) := by
  unfold conjunctionSplitter Term.conjunctionSplitter
  change Algebra.app (Algebra.app (Algebra.denote _) s₁) s₂ = _
  rw [Algebra.closed_abstract_apply_two, Expr.eval_foldl_app, List.map_replicate]
  rfl

/-- No restriction on the first input class is needed. -/
theorem conjunctionSplitter_splits (n : Nat) (X₁ X₂ : Set Behavior)
    (hkill : ∀ s ∈ X₂, applyList s (List.replicate n ⊥) = ⊥) :
    Splits (conjunctionSplitter n) X₁ X₂ := by
  intro s₁ _ s₂ hs₂
  rw [conjunctionSplitter_apply]
  by_cases h₁ : s₁ = ⊥
  · rw [h₁, div_bot, hkill s₂ hs₂]
    simp only [ne_eq, not_true_eq_false, false_and]
  · rw [div_eq_top_of_ne_bot h₁]
    exact (not_congr (applyList_top_eq_bot_iff n s₂)).trans
      (by simp only [h₁, ne_eq, not_false_eq_true, true_and])

/-- Swapping arguments swaps the two classes. -/
theorem Splits.swap {c : Behavior} {X₁ X₂ : Set Behavior} (h : Splits c X₁ X₂) :
    Splits (app (Algebra.denote .c) c) X₂ X₁ := by
  intro s₂ hs₂ s₁ hs₁
  rw [show app (app (app (Algebra.denote .c) c) s₂) s₁ = app (app c s₁) s₂ from
    Algebra.c_apply c s₂ s₁]
  exact (h s₁ hs₁ s₂ hs₂).trans and_comm

-- The symbolic two-hole form avoids a separate short-arity branch.
private theorem killable_of_symbolic_head (t : HeadExpr (Fin 2)) (X Y : Set Behavior)
    (ht : t.eval (fun _ => ⊤) ≠ ⊥)
    (h00 : t.eval (fun _ => ⊥) = ⊥)
    (hx : ∀ s ∈ X, t.eval (Fin.cases s (fun _ => ⊥)) = ⊥)
    (hy : ∀ s ∈ Y, t.eval (Fin.cases ⊥ (fun _ => s)) = ⊥) :
    UniformlyKillable X ∨ UniformlyKillable Y := by
  obtain ⟨n, result, h⟩ := t.hasHead_iff_top_ne_bot.mpr ht
  have hn (hr : result.eval (Sum.elim (fun _ => ⊥) (fun _ => ⊤)) = ⊤) : False := by
    have hb := h.bound (fun _ => ⊥)
    rw [hr, h00, applyList_bot] at hb
    exact top_ne_bot (hb.antisymm _root_.bot_le)
  cases result with
  | top => exact (hn rfl).elim
  | var a args =>
    cases a with
    | inr i => exact (hn (applyList_top _)).elim
    | inl hole =>
      have bound (env : Fin 2 → Behavior) (he : t.eval env = ⊥) :
          applyList (env hole) (List.replicate args.length ⊥) = ⊥ := by
        have hb := h.bound env
        rw [he, applyList_bot] at hb
        change applyList (env hole) (args.map (HeadExpr.eval (Sum.elim env (fun _ => ⊤)))) ≤ ⊥ at hb
        have hl := applyList_bot_le (env hole)
          (args.map (HeadExpr.eval (Sum.elim env (fun _ => ⊤))))
        rw [List.length_map] at hl
        exact (hl.trans hb).antisymm _root_.bot_le
      by_cases hz : hole = 0
      · left
        refine ⟨args.length, fun s hs => ?_⟩
        simpa only [hz, Fin.cases_zero] using bound _ (hx s hs)
      · right
        have ho : hole = 1 := by omega
        refine ⟨args.length, fun s hs => ?_⟩
        simpa only [ho, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ] using
          bound _ (hy s hs)

theorem Splits.uniformlyKillable_or {c : Behavior} {X Y : Set Behavior}
    (hc : Splits c X Y) (hX : ⊥ ∈ X) (hY : ⊥ ∈ Y) :
    UniformlyKillable X ∨ UniformlyKillable Y := by
  classical
  by_cases hx : ∃ s ∈ X, s ≠ ⊥
  · obtain ⟨s, hs, hsb⟩ := hx
    by_cases hy : ∃ u ∈ Y, u ≠ ⊥
    · obtain ⟨u, hu, hub⟩ := hy
      induction c using Quotient.inductionOn with | h c
      let t : HeadExpr (Fin 2) := .app (.app (.const c) (.var 0)) (.var 1)
      apply killable_of_symbolic_head t X Y
      · change app (app (ofCode c) ⊤) ⊤ ≠ ⊥
        intro he
        have hl : app (app (ofCode c) s) u ≤ app (app (ofCode c) ⊤) ⊤ :=
          app_mono (app_mono le_rfl _root_.le_top) _root_.le_top
        exact ((hc s hs u hu).mpr ⟨hsb, hub⟩) ((hl.trans_eq he).antisymm _root_.bot_le)
      · change app (app (ofCode c) ⊥) ⊥ = ⊥
        by_contra hn
        exact ((hc ⊥ hX ⊥ hY).mp hn).1 rfl
      · intro a ha
        change app (app (ofCode c) a) ⊥ = ⊥
        by_contra hn
        exact ((hc a ha ⊥ hY).mp hn).2 rfl
      · intro a ha
        change app (app (ofCode c) ⊥) a = ⊥
        by_contra hn
        exact ((hc ⊥ hX a ha).mp hn).1 rfl
    · right
      refine ⟨0, fun a ha => ?_⟩
      by_contra hn
      exact hy ⟨a, ha, hn⟩
  · left
    refine ⟨0, fun a ha => ?_⟩
    by_contra hn
    exact hx ⟨a, ha, hn⟩

/-- Exact binary characterization, including classes with no convergent member. -/
theorem exists_splits_iff (X₁ X₂ : Set Behavior) (h₁ : ⊥ ∈ X₁) (h₂ : ⊥ ∈ X₂) :
    (∃ c, Splits c X₁ X₂) ↔ UniformlyKillable X₁ ∨ UniformlyKillable X₂ := by
  constructor
  · rintro ⟨c, hc⟩
    exact hc.uniformlyKillable_or h₁ h₂
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨_, (conjunctionSplitter_splits n X₂ X₁ hn).swap⟩
    · exact ⟨_, conjunctionSplitter_splits n X₁ X₂ hn⟩

/-- A class containing TOP cannot have an all-bottom killing bound. -/
theorem not_uniformlyKillable_of_top_mem {X : Set Behavior} (ht : ⊤ ∈ X) :
    ¬ UniformlyKillable X := by
  rintro ⟨n, hn⟩
  exact top_ne_bot ((applyList_top _).symm.trans (hn ⊤ ht))

theorem not_splits_of_bot_top_mem {c : Behavior} {X₁ X₂ : Set Behavior}
    (hb₁ : ⊥ ∈ X₁) (ht₁ : ⊤ ∈ X₁) (hb₂ : ⊥ ∈ X₂) (ht₂ : ⊤ ∈ X₂) :
    ¬ Splits c X₁ X₂ := by
  intro hc
  exact (hc.uniformlyKillable_or hb₁ hb₂).elim
    (not_uniformlyKillable_of_top_mem ht₁) (not_uniformlyKillable_of_top_mem ht₂)

end Hstar.Observation.Behavior
