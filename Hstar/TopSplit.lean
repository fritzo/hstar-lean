module

import Hstar.ExactStrictness
import Hstar.Eta.Projections
public import Hstar.Bohm
public import Hstar.Head.Exposure
import Hstar.CallbackObservations

/-!
# TOP in two places splits into a join

TOP is absorbing for application, so on a successful branch of a finite
Böhm tree the first TOP that reaches head position decides convergence.
Hence a definable function applied to TOP in two argument places is the
join of the two applications with one of those places lowered to BOT:

  `f TOP TOP = f TOP BOT ⊔ f BOT TOP`.

Lower bounds for an output containing several TOP subterms therefore split
into one obligation per TOP subterm.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior Context)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)

/-- The behavior of a Boolean flag: TOP for `true`, BOT for `false`. -/
def flag (b : Bool) : Behavior := if b then TOP else ⊥

@[simp] theorem flag_true : flag true = TOP := rfl
@[simp] theorem flag_false : flag false = ⊥ := rfl

private theorem applyList_ne_bot_of_app {f : Behavior} {xs : List Behavior}
    (h : applyList f xs ≠ ⊥) : f ≠ ⊥ := by
  intro hf
  rw [hf, applyList_bot] at h
  exact h rfl

/-- On a finite Böhm tree whose environment and pending arguments are TOP or
BOT, a convergent run with the joined flags converges with one of the two
flag sets alone. -/
theorem Bohm.flag_split {n : Nat} (b : Bohm n) (eA eB : Fin n → Bool)
    (xA xB : List Bool) (hlen : xA.length = xB.length)
    (h : applyList (b.denote (fun i => flag (eA i || eB i)))
      ((List.zipWith (· || ·) xA xB).map flag) ≠ ⊥) :
    applyList (b.denote (fun i => flag (eA i))) (xA.map flag) ≠ ⊥ ∨
      applyList (b.denote (fun i => flag (eB i))) (xB.map flag) ≠ ⊥ := by
  match b with
  | .bot => rw [Bohm.denote_bot, applyList_bot] at h; exact absurd rfl h
  | .top =>
    left
    rw [Bohm.denote_top, applyList_top]
    exact Behavior.bot_ne_top.symm
  | .join a c =>
    rw [Bohm.denote_join, applyList_sup] at h
    by_cases ha : applyList (a.denote (fun i => flag (eA i || eB i)))
        ((List.zipWith (· || ·) xA xB).map flag) = ⊥
    · rw [ha, bot_sup_eq] at h
      rcases c.flag_split eA eB xA xB hlen h with hc | hc
      · left
        rw [Bohm.denote_join, applyList_sup]
        exact fun he => hc (le_bot_iff.mp (le_sup_right.trans he.le))
      · right
        rw [Bohm.denote_join, applyList_sup]
        exact fun he => hc (le_bot_iff.mp (le_sup_right.trans he.le))
    · rcases a.flag_split eA eB xA xB hlen ha with hc | hc
      · left
        rw [Bohm.denote_join, applyList_sup]
        exact fun he => hc (le_bot_iff.mp (le_sup_left.trans he.le))
      · right
        rw [Bohm.denote_join, applyList_sup]
        exact fun he => hc (le_bot_iff.mp (le_sup_left.trans he.le))
  | .lam c =>
    match xA, xB, hlen with
    | [], [], _ =>
      have hn := app_top_ne_bot (applyList_ne_bot_of_app (xs := []) h)
      rw [Bohm.denote_lam_apply] at hn
      have he (e : Fin n → Bool) : (Fin.cases TOP (fun i => flag (e i)) : Fin (n + 1) → Behavior) =
          fun i => flag ((Fin.cases true e : Fin (n + 1) → Bool) i) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [he] at hn
      have hn' : applyList (c.denote fun i => flag ((Fin.cases true eA : Fin (n + 1) → Bool) i ||
          (Fin.cases true eB : Fin (n + 1) → Bool) i)) (List.map flag ([] : List Bool)) ≠ ⊥ := by
        have hf : (fun i => flag ((Fin.cases true eA : Fin (n + 1) → Bool) i ||
            (Fin.cases true eB : Fin (n + 1) → Bool) i)) =
            fun i => flag ((Fin.cases true (fun j => eA j || eB j) : Fin (n + 1) → Bool) i) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        rw [hf]
        exact hn
      rcases c.flag_split _ _ [] [] rfl hn' with hc | hc
      · left
        intro hb
        apply hc
        change c.denote _ = ⊥
        rw [← he, ← Bohm.denote_lam_apply, show Bohm.denote _ (Bohm.lam c) = ⊥ from hb, bot_apply]
      · right
        intro hb
        apply hc
        change c.denote _ = ⊥
        rw [← he, ← Bohm.denote_lam_apply, show Bohm.denote _ (Bohm.lam c) = ⊥ from hb, bot_apply]
    | a :: xA, b :: xB, hlen =>
      simp only [List.zipWith_cons_cons, List.map_cons, applyList, Bohm.denote_lam_apply] at h ⊢
      have he (x : Bool) (e : Fin n → Bool) :
          (Fin.cases (flag x) (fun i => flag (e i)) : Fin (n + 1) → Behavior) =
            fun i => flag ((Fin.cases x e : Fin (n + 1) → Bool) i) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have hf : (Fin.cases (flag (a || b)) (fun i => flag (eA i || eB i)) :
          Fin (n + 1) → Behavior) = fun i => flag ((Fin.cases a eA : Fin (n + 1) → Bool) i ||
            (Fin.cases b eB : Fin (n + 1) → Bool) i) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [hf] at h
      rw [he, he]
      exact c.flag_split _ _ xA xB (Nat.succ.inj hlen) h
  | .kon c =>
    match xA, xB, hlen with
    | [], [], _ =>
      have hn := app_top_ne_bot (applyList_ne_bot_of_app (xs := []) h)
      rw [Bohm.denote_kon_apply] at hn
      rcases c.flag_split eA eB [] [] rfl hn with hc | hc
      · left
        intro hb
        apply hc
        change c.denote _ = ⊥
        rw [← Bohm.denote_kon_apply _ c TOP, show Bohm.denote _ (Bohm.kon c) = ⊥ from hb, bot_apply]
      · right
        intro hb
        apply hc
        change c.denote _ = ⊥
        rw [← Bohm.denote_kon_apply _ c TOP, show Bohm.denote _ (Bohm.kon c) = ⊥ from hb, bot_apply]
    | a :: xA, b :: xB, hlen =>
      simp only [List.zipWith_cons_cons, List.map_cons, applyList, Bohm.denote_kon_apply] at h ⊢
      exact c.flag_split eA eB xA xB (Nat.succ.inj hlen) h
  | .head v args =>
    rw [Bohm.denote_head_values] at h ⊢
    rw [Bohm.denote_head_values]
    cases hA : eA v
    · cases hB : eB v
      · rw [hA, hB] at h
        simp only [Bool.or_false, flag_false, applyList_bot] at h
        exact absurd rfl h
      · right
        simp only [flag_true, applyList_top]
        exact Behavior.bot_ne_top.symm
    · left
      simp only [flag_true, applyList_top]
      exact Behavior.bot_ne_top.symm

namespace Observation.Behavior

/-- TOP sequentiality for two argument places of an arbitrary behavior. -/
theorem app_top_top_ne_bot (f : Behavior) (h : app (app f TOP) TOP ≠ ⊥) :
    app (app f TOP) ⊥ ≠ ⊥ ∨ app (app f ⊥) TOP ≠ ⊥ := by
  obtain ⟨t, ht⟩ := ofCode_surjective (TOP : Behavior)
  let c : Context := .appLeft (.appLeft .hole t) t
  have hc (x : Behavior) : c.act x = app (app x TOP) TOP := by
    change app (app x (ofCode t)) (ofCode t) = _
    rw [ht]
  obtain ⟨b, hb, hn⟩ := c.bohm_ne_bot (show c.act f ≠ ⊥ by rwa [hc])
  rw [hc] at hn
  have hs := b.flag_split Fin.elim0 Fin.elim0 [true, false] [false, true] rfl
  have he : (fun i : Fin 0 => flag (Fin.elim0 i || Fin.elim0 i)) = fun i => flag (Fin.elim0 i) :=
    funext (fun i => Fin.elim0 i)
  have hz : (fun i : Fin 0 => flag (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Bool.true_or, Bool.false_or,
    List.map_cons, List.map_nil, flag_true, flag_false, applyList, he, hz] at hs
  rcases hs hn with h1 | h1
  · left
    exact fun hb' => h1 (le_bot_iff.mp ((app_mono (app_mono hb le_rfl) le_rfl).trans hb'.le))
  · right
    exact fun hb' => h1 (le_bot_iff.mp ((app_mono (app_mono hb le_rfl) le_rfl).trans hb'.le))

/-- A definable function applied to TOP in two places is the join of the
two applications with one place lowered to BOT. -/
theorem app_top_top (f : Behavior) :
    app (app f TOP) TOP = app (app f TOP) ⊥ ⊔ app (app f ⊥) TOP := by
  apply le_antisymm ?_ (sup_le (app_mono le_rfl _root_.bot_le) (app_mono (app_mono le_rfl _root_.bot_le) le_rfl))
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨k, hk⟩ := c.represent
  let g : Behavior := app (app (Algebra.denote .b) (app (Algebra.denote .b) k)) f
  have hg (x y : Behavior) : app (app g x) y = c.act (app (app f x) y) := by
    change app (app (app (app (Algebra.denote .b) (app (Algebra.denote .b) k)) f) x) y = _
    have h1 : app (app (app (Algebra.denote .b) (app (Algebra.denote .b) k)) f) x =
        app (app (Algebra.denote .b) k) (app f x) := Algebra.b_apply _ _ _
    have h2 : app (app (app (Algebra.denote .b) k) (app f x)) y = app k (app (app f x) y) :=
      Algebra.b_apply _ _ _
    rw [h1, h2, hk]
  rw [← hg] at hc
  rcases app_top_top_ne_bot g hc with h1 | h1
  · rw [hg] at h1
    exact fun hb => h1 (le_bot_iff.mp ((c.act_mono le_sup_left).trans hb.le))
  · rw [hg] at h1
    exact fun hb => h1 (le_bot_iff.mp ((c.act_mono le_sup_right).trans hb.le))

end Observation.Behavior
end Hstar
