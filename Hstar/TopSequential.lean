module

public import Hstar.BohmRigidity
import Hstar.BohmStrictness
import Hstar.ExactStrictness
import Hstar.HeadReadback
import Mathlib.Data.Fin.VecNotation

/-!
# Sequentiality with TOP as the error value

If a binary function distinguishes two argument pairs at a two-point test,
then its computation has a first demand on a coordinate where the pairs
differ. Replacing that one coordinate by TOP makes the whole output TOP.
This is the finite obstruction used to classify functions on BOOL.
-/

@[expose] public section

namespace Hstar

open Observation Observation.Behavior

theorem Bohm.hasRigid_eq_false {n : Nat} (b : Bohm n) (e : Fin n → Bool)
    (h : ∀ i, e i = false) : b.hasRigid e = false := by
  cases b with
  | bot | top => rfl
  | join a c =>
    simp only [Bohm.hasRigid, Bool.or_eq_false_iff]
    exact ⟨a.hasRigid_eq_false e h, c.hasRigid_eq_false e h⟩
  | lam c =>
    exact c.hasRigid_eq_false _ (fun i => Fin.cases rfl (fun j => h j) i)
  | kon c => exact c.hasRigid_eq_false e h
  | head v args => exact h v

/-- Without a root head in either mask, convergence depends only on the
values outside the masks, provided those values are BOT or TOP. -/
theorem Bohm.ne_bot_of_not_hasRigid {n : Nat} (b : Bohm n) (e₀ e₁ : Fin n → Bool)
    (h₀ : b.hasRigid e₀ = false) (h₁ : b.hasRigid e₁ = false)
    (env env' : Fin n → Behavior)
    (hag : ∀ i, e₀ i = false → e₁ i = false → env i = env' i)
    (hval : ∀ i, e₀ i = false → e₁ i = false → env i = ⊥ ∨ env i = ⊤)
    (hne : b.denote env ≠ ⊥) : b.denote env' ≠ ⊥ := by
  cases b with
  | bot => simp at hne
  | top => simp only [Bohm.denote_top]; exact Behavior.bot_ne_top.symm
  | join a c =>
    simp only [Bohm.hasRigid, Bool.or_eq_false_iff] at h₀ h₁
    rw [Bohm.denote_join] at hne ⊢
    by_cases ha : a.denote env = ⊥
    · have hc : c.denote env ≠ ⊥ := by
        intro hc
        exact hne (by rw [ha, hc, bot_sup_eq])
      intro hbot
      exact c.ne_bot_of_not_hasRigid e₀ e₁ h₀.2 h₁.2 env env' hag hval hc
        (le_bot_iff.mp (le_sup_right.trans hbot.le))
    · intro hbot
      exact a.ne_bot_of_not_hasRigid e₀ e₁ h₀.1 h₁.1 env env' hag hval ha
        (le_bot_iff.mp (le_sup_left.trans hbot.le))
  | lam c =>
    change c.hasRigid (Fin.cases false e₀) = false at h₀
    change c.hasRigid (Fin.cases false e₁) = false at h₁
    have hin := app_top_ne_bot hne
    rw [Bohm.denote_lam_apply] at hin
    have hout := c.ne_bot_of_not_hasRigid _ _ h₀ h₁ (Fin.cases ⊤ env) (Fin.cases ⊤ env')
      (fun i => Fin.cases (fun _ _ => rfl) (fun j h h' => hag j h h') i)
      (fun i => Fin.cases (fun _ _ => Or.inr rfl) (fun j h h' => hval j h h') i) hin
    intro hbot
    apply hout
    rw [← Bohm.denote_lam_apply, hbot, bot_apply]
  | kon c =>
    change c.hasRigid e₀ = false at h₀
    change c.hasRigid e₁ = false at h₁
    have hin := app_top_ne_bot hne
    rw [Bohm.denote_kon_apply] at hin
    have hout := c.ne_bot_of_not_hasRigid e₀ e₁ h₀ h₁ env env' hag hval hin
    intro hbot
    apply hout
    rw [← Bohm.denote_kon_apply env' c ⊤, hbot, bot_apply]
  | head v args =>
    have hv₀ : e₀ v = false := h₀
    have hv₁ : e₁ v = false := h₁
    rw [Bohm.denote_head_values] at hne ⊢
    rcases hval v hv₀ hv₁ with hb | ht
    · rw [hb, applyList_bot] at hne
      exact False.elim (hne rfl)
    · rw [← hag v hv₀ hv₁, ht, applyList_top]
      exact Behavior.bot_ne_top.symm

/-- A convergent open head expression has a convergent finite readback. -/
theorem exists_normalReadback_ne_bot {m : Nat} (t : HeadExpr (Fin m))
    (env : Fin m → Code) (h : t.eval (fun v => ofCode (env v)) ≠ ⊥) :
    ∃ n, (normalReadback n t).denote (fun v => ofCode (env v)) ≠ ⊥ := by
  rw [HeadExpr.eval_instantiate] at h
  have hc : Converges (t.instantiate env) := (converges_iff_ne_bot _).mpr h
  obtain ⟨j, hj⟩ := (probe_nil _).mpr hc
  obtain ⟨n, hn⟩ := hj.bounded
  refine ⟨n, fun hbot => ?_⟩
  have hd := normalReadback_demand n t env (fun v => ofCode (env v))
    (fun v => Demand.refl n (env v))
  have he := hd.observe (Demand.list_refl (n - 1) _) hn
  rw [hbot, applyList_bot] at he
  exact Behavior.bot_ne_top he

/-- If `f` converges at `(x, y, a, b)` for test values `a, b` but not at
`(x', y', a, b)`, then a coordinate where the pairs differ is demanded
first. Setting that coordinate of `(x', y')` to TOP makes the output TOP. -/
theorem top_sequential (f x y x' y' a b : Behavior)
    (ha : a = ⊥ ∨ a = ⊤) (hb : b = ⊥ ∨ b = ⊤)
    (hne : applyList f [x, y, a, b] ≠ ⊥) :
    applyList f [x', y', a, b] ≠ ⊥ ∨
      (x ≠ x' ∧ applyList f [⊤, y', ⊥, ⊥] = ⊤) ∨
      (y ≠ y' ∧ applyList f [x', ⊤, ⊥, ⊥] = ⊤) := by
  classical
  obtain ⟨cf, rfl⟩ : ∃ c, ofCode c = f := Quotient.exists_rep f
  obtain ⟨cx, hcx⟩ : ∃ c, ofCode c = x := Quotient.exists_rep x
  obtain ⟨cy, hcy⟩ : ∃ c, ofCode c = y := Quotient.exists_rep y
  let s₀ : HeadExpr (Fin 4) := if x = x' then .const cx else .var 0
  let s₁ : HeadExpr (Fin 4) := if y = y' then .const cy else .var 1
  let t : HeadExpr (Fin 4) :=
    .app (.app (.app (.app (.const cf) s₀) s₁) (.var 2)) (.var 3)
  let envOf (u v p q : Behavior) : Fin 4 → Behavior :=
    ![if x = x' then ⊥ else u, if y = y' then ⊥ else v, p, q]
  have heval (u v p q : Behavior) (hu : x = x' → u = x) (hv : y = y' → v = y) :
      t.eval (envOf u v p q) = applyList (ofCode cf) [u, v, p, q] := by
    have h₀ : s₀.eval (envOf u v p q) = u := by
      by_cases h : x = x'
      · simp only [s₀, h, ↓reduceIte, HeadExpr.eval]; rw [hcx, hu h]
      · simp [s₀, envOf, h, HeadExpr.eval]
    have h₁ : s₁.eval (envOf u v p q) = v := by
      by_cases h : y = y'
      · simp only [s₁, h, ↓reduceIte, HeadExpr.eval]; rw [hcy, hv h]
      · simp [s₁, envOf, h, HeadExpr.eval]
    simp only [t, HeadExpr.eval, h₀, h₁, applyList]
    rfl
  let e₀ : Fin 4 → Bool := fun i => decide (i = 0 ∧ x ≠ x')
  let e₁ : Fin 4 → Bool := fun i => decide (i = 1 ∧ y ≠ y')
  by_cases r₀ : ∃ n, (normalReadback n t).hasRigid e₀ = true
  · obtain ⟨n, hn⟩ := r₀
    have hx : x ≠ x' := by
      intro h
      have := (normalReadback n t).hasRigid_eq_false e₀ (fun i => by simp [e₀, h])
      simp [this] at hn
    refine Or.inr (Or.inl ⟨hx, ?_⟩)
    have htop := (normalReadback n t).hasRigid_denote_top e₀ hn (envOf ⊤ y' ⊥ ⊥) (by
      intro i hi
      have hi0 : i = 0 := (of_decide_eq_true hi).1
      subst hi0
      simp [envOf, hx])
    have hle := normalReadback_le n t (envOf ⊤ y' ⊥ ⊥)
    rw [htop, heval ⊤ y' ⊥ ⊥ (fun h => absurd h hx) (fun h => h.symm)] at hle
    exact top_le_iff.mp hle
  by_cases r₁ : ∃ n, (normalReadback n t).hasRigid e₁ = true
  · obtain ⟨n, hn⟩ := r₁
    have hy : y ≠ y' := by
      intro h
      have := (normalReadback n t).hasRigid_eq_false e₁ (fun i => by simp [e₁, h])
      simp [this] at hn
    refine Or.inr (Or.inr ⟨hy, ?_⟩)
    have htop := (normalReadback n t).hasRigid_denote_top e₁ hn (envOf x' ⊤ ⊥ ⊥) (by
      intro i hi
      have hi1 : i = 1 := (of_decide_eq_true hi).1
      subst hi1
      simp [envOf, hy])
    have hle := normalReadback_le n t (envOf x' ⊤ ⊥ ⊥)
    rw [htop, heval x' ⊤ ⊥ ⊥ (fun h => h.symm) (fun h => absurd h hy)] at hle
    exact top_le_iff.mp hle
  left
  have hf₀ : ∀ n, (normalReadback n t).hasRigid e₀ = false := fun n => by
    simpa using fun h => r₀ ⟨n, h⟩
  have hf₁ : ∀ n, (normalReadback n t).hasRigid e₁ = false := fun n => by
    simpa using fun h => r₁ ⟨n, h⟩
  let p := envOf x y a b
  let q := envOf x' y' a b
  have hp : t.eval p ≠ ⊥ := by
    rw [heval x y a b (fun _ => rfl) (fun _ => rfl)]
    exact hne
  obtain ⟨cp, hcp⟩ : ∃ c : Fin 4 → Code, (fun v => ofCode (c v)) = p :=
    ⟨fun v => Quotient.out (p v), funext fun v => Quotient.out_eq (p v)⟩
  rw [← hcp] at hp
  obtain ⟨n, hn⟩ := exists_normalReadback_ne_bot t cp hp
  rw [hcp] at hn
  have hx₀ : e₀ 0 = false → x = x' := fun h => by
    by_contra hx
    simp [e₀, hx] at h
  have hy₁ : e₁ 1 = false → y = y' := fun h => by
    by_contra hy
    simp [e₁, hy] at h
  have hag : ∀ i, e₀ i = false → e₁ i = false → p i = q i := by
    intro i h₀ h₁
    match i, h₀, h₁ with
    | ⟨0, _⟩, h₀, _ =>
      have := hx₀ h₀
      change p 0 = q 0
      simp [p, q, envOf, this]
    | ⟨1, _⟩, _, h₁ =>
      have := hy₁ h₁
      change p 1 = q 1
      simp [p, q, envOf, this]
    | ⟨2, _⟩, _, _ => rfl
    | ⟨3, _⟩, _, _ => rfl
  have hval : ∀ i, e₀ i = false → e₁ i = false → p i = ⊥ ∨ p i = ⊤ := by
    intro i h₀ h₁
    match i, h₀, h₁ with
    | ⟨0, _⟩, h₀, _ =>
      have := hx₀ h₀
      change p 0 = ⊥ ∨ p 0 = ⊤
      simp [p, envOf, this]
    | ⟨1, _⟩, _, h₁ =>
      have := hy₁ h₁
      change p 1 = ⊥ ∨ p 1 = ⊤
      simp [p, envOf, this]
    | ⟨2, _⟩, _, _ => exact ha
    | ⟨3, _⟩, _, _ => exact hb
  have hq := (normalReadback n t).ne_bot_of_not_hasRigid e₀ e₁ (hf₀ n) (hf₁ n) p q
    hag hval hn
  intro hbot
  apply hq
  have hle := normalReadback_le n t q
  rw [heval x' y' a b (fun h => h ▸ rfl) (fun h => h ▸ rfl), hbot] at hle
  exact le_bot_iff.mp hle

end Hstar
