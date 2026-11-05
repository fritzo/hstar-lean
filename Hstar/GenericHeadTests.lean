module

public import Hstar.HeadExposure
import Hstar.BohmStrictness
import Hstar.HeadReadback
import Mathlib.Data.List.OfFn

/-!
# Generic head tests on arbitrary finite programs

Free variables represent unknown payloads. Fresh probe variables
stand for binders exposed while seeking a head normal form. Neither the
program nor its payloads are assumed to normalize. A passing certificate
is sound even with joins; an opaque-head failure is exact for join-free
programs. Absence of any symbolic head implies divergence under every
payload assignment.
-/

@[expose] public section

namespace Hstar.Observation

namespace HeadExpr

def mapVars {α β : Type} (ρ : α → β) : HeadExpr α → HeadExpr β
  | .var a => .var (ρ a)
  | .const t => .const t
  | .app f x => .app (f.mapVars ρ) (x.mapVars ρ)

def substVars {α β : Type} (σ : α → HeadExpr β) : HeadExpr α → HeadExpr β
  | .var a => σ a
  | .const t => .const t
  | .app f x => .app (f.substVars σ) (x.substVars σ)

theorem eval_mapVars {α β : Type} (t : HeadExpr α) (ρ : α → β) (env : β → Behavior) :
    (t.mapVars ρ).eval env = t.eval (fun a => env (ρ a)) := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ Behavior.app hf hx

theorem eval_substVars {α β : Type} (t : HeadExpr α) (σ : α → HeadExpr β)
    (env : β → Behavior) :
    (t.substVars σ).eval env = t.eval (fun a => (σ a).eval env) := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ Behavior.app hf hx

theorem eval_mono {α : Type} (t : HeadExpr α) {env env' : α → Behavior}
    (he : ∀ a, env a ≤ env' a) : t.eval env ≤ t.eval env' := by
  induction t with
  | var a => exact he a
  | const => exact le_rfl
  | app f x hf hx => exact Behavior.app_mono hf hx

theorem eraseTop_mapVars {α β : Type} (t : HeadExpr α) (ρ : α → β) :
    (t.mapVars ρ).eraseTop = t.eraseTop := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ Code.app hf hx

theorem eval_top_eq_eraseTop {α : Type} (t : HeadExpr α) :
    t.eval (fun _ => ⊤) = Behavior.ofCode t.eraseTop := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ Behavior.app hf hx

end HeadExpr

def Code.joinFree : Code → Bool
  | .j => false
  | .app f x => f.joinFree && x.joinFree
  | _ => true

def HeadExpr.joinFree {α : Type} : HeadExpr α → Bool
  | .var _ => true
  | .const t => t.joinFree
  | .app f x => f.joinFree && x.joinFree

theorem HeadExpr.joinFree_mapVars {α β : Type} (t : HeadExpr α) (ρ : α → β) :
    (t.mapVars ρ).joinFree = t.joinFree := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ (· && ·) hf hx

theorem HeadExpr.joinFree_substVars {α β : Type} (t : HeadExpr α)
    (σ : α → HeadExpr β) (ht : t.joinFree = true) (hs : ∀ a, (σ a).joinFree = true) :
    (t.substVars σ).joinFree = true := by
  induction t with
  | var a => exact hs a
  | const => exact ht
  | app f x hf hx =>
    obtain ⟨hfa, hxa⟩ := Bool.and_eq_true_iff.mp ht
    exact Bool.and_eq_true_iff.mpr ⟨hf hfa, hx hxa⟩

/-- Excluding joins upgrades the existing lower-bound replay to equality. -/
theorem HeadExposure.exact_of_joinFree {α : Type} {t : HeadExpr α}
    {args : List (HeadExpr α)} {result : HeadResult α}
    (h : HeadExposure t args result) (ht : t.joinFree = true)
    (ha : ∀ a ∈ args, a.joinFree = true) (env : α → Behavior) :
    result.eval env = t.evalStack env args := by
  have hs (f g x : Behavior) :
      Behavior.app (Behavior.app (Behavior.app (Behavior.ofCode .s) f) g) x =
        Behavior.app (Behavior.app f x) (Behavior.app g x) := Algebra.s_apply _ _ _
  have hk (x y : Behavior) : Behavior.app (Behavior.app (Behavior.ofCode .k) x) y = x :=
    Algebra.k_apply _ _
  have hi (x : Behavior) : Behavior.app (Behavior.ofCode .ident) x = x := by
    rw [Behavior.primitive_i_eq]
    exact Behavior.identity_apply x
  have hb (f g x : Behavior) :
      Behavior.app (Behavior.app (Behavior.app (Behavior.ofCode .compose) f) g) x =
        Behavior.app f (Behavior.app g x) := by
    rw [Behavior.primitive_b_eq]
    exact Algebra.b_apply _ _ _
  have hw (f x : Behavior) : Behavior.app (Behavior.app (Behavior.ofCode .copy) f) x =
      Behavior.app (Behavior.app f x) x := by
    rw [Behavior.primitive_w_eq]
    exact Algebra.w_apply _ _
  induction h with
  | top args => exact (Behavior.applyList_top _).symm
  | var => rfl
  | app h ih =>
    obtain ⟨hf, hx⟩ := Bool.and_eq_true_iff.mp ht
    apply ih hf
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hx
    · exact ha a hm
  | constApp h ih =>
    obtain ⟨hf, hx⟩ := Bool.and_eq_true_iff.mp ht
    apply ih hf
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hx
    · exact ha a hm
  | @s f g x args result h ih =>
    have hf := ha f (by simp)
    have hg := ha g (by simp)
    have hx := ha x (by simp)
    have hh := ih (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hf, hx⟩, Bool.and_eq_true_iff.mpr ⟨hg, hx⟩⟩)
      (fun a hm => ha a (by simp [hm]))
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hs] using hh
  | k h ih =>
    have hh := ih (ha _ (by simp)) (fun a hm => ha a (by simp [hm]))
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hk] using hh
  | i h ih =>
    have hh := ih (ha _ (by simp)) (fun a hm => ha a (by simp [hm]))
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hi] using hh
  | @b f g x args result h ih =>
    have hf := ha f (by simp)
    have hg := ha g (by simp)
    have hx := ha x (by simp)
    have hh := ih (Bool.and_eq_true_iff.mpr ⟨hf, Bool.and_eq_true_iff.mpr ⟨hg, hx⟩⟩)
      (fun a hm => ha a (by simp [hm]))
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hb] using hh
  | @w f x args result h ih =>
    have hf := ha f (by simp)
    have hx := ha x (by simp)
    have hh := ih (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hf, hx⟩, hx⟩)
      (fun a hm => ha a (by simp [hm]))
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hw] using hh
  | jLeft => cases ht
  | jRight => cases ht

namespace Behavior

theorem applyList_top_eq_bot_iff (n : Nat) (f : Behavior) :
    applyList f (List.replicate n ⊤) = ⊥ ↔ f = ⊥ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, applyList, ih]
    constructor
    · intro h
      apply ext
      intro x
      rw [bot_apply]
      exact ((app_mono le_rfl (_root_.le_top : x ≤ ⊤)).trans_eq h).antisymm _root_.bot_le
    · intro h
      rw [h, bot_apply]

end Behavior

/-- Opaque variables are on the left; fresh binder probes are on the right. -/
def HeadTest {α : Type} (t : HeadExpr α) (n : Nat) (result : HeadResult (α ⊕ Fin n)) : Prop :=
  HeadExposure (t.mapVars Sum.inl)
    (List.ofFn (fun i : Fin n => HeadExpr.var (Sum.inr i))) result

def HeadResult.testPasses {α : Type} {n : Nat} : HeadResult (α ⊕ Fin n) → Bool
  | .top | .var (.inr _) _ => true
  | .var (.inl _) _ => false

def HeadExpr.HasHead {α : Type} (t : HeadExpr α) : Prop :=
  ∃ n result, HeadTest t n result

theorem HeadTest.bound {α : Type} {t : HeadExpr α} {n : Nat}
    {result : HeadResult (α ⊕ Fin n)} (h : HeadTest t n result) (env : α → Behavior) :
    result.eval (Sum.elim env (fun _ => ⊤)) ≤
      Behavior.applyList (t.eval env) (List.replicate n ⊤) := by
  simpa only [HeadExpr.evalStack, HeadExpr.eval_mapVars, Sum.elim_inl, List.map_ofFn,
    Function.comp_def, HeadExpr.eval, Sum.elim_inr, List.ofFn_const] using
    h.sound (Sum.elim env (fun _ => ⊤))

theorem HeadTest.pass_sound {α : Type} {t : HeadExpr α} {n : Nat}
    {result : HeadResult (α ⊕ Fin n)} (h : HeadTest t n result)
    (hp : result.testPasses = true) (env : α → Behavior) : t.eval env ≠ ⊥ := by
  have hb := h.bound env
  have hr : result.eval (Sum.elim env (fun _ => ⊤)) = ⊤ := by
    cases result with
    | top => rfl
    | var a args =>
      cases a with
      | inl a => cases hp
      | inr i => exact Behavior.applyList_top _
  rw [hr] at hb
  intro he
  rw [he, Behavior.applyList_bot] at hb
  exact top_ne_bot (hb.antisymm _root_.bot_le)

theorem HeadTest.fail_bot {α : Type} {t : HeadExpr α} {n : Nat}
    {payload : α} {args : List (HeadExpr (α ⊕ Fin n))}
    (h : HeadTest t n (.var (.inl payload) args)) (ht : t.joinFree = true) :
    t.eval (fun _ => ⊥) = ⊥ := by
  have ht' : (t.mapVars (Sum.inl : α → α ⊕ Fin n)).joinFree = true := by
    rwa [HeadExpr.joinFree_mapVars]
  have hp : ∀ a ∈ List.ofFn (fun i : Fin n => HeadExpr.var (Sum.inr i : α ⊕ Fin n)),
      a.joinFree = true := by
    intro a ha
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
    rw [← hi]
    rfl
  have hh := h.exact_of_joinFree ht' hp
    (Sum.elim (fun _ => ⊥) (fun _ => ⊤))
  have hb : Behavior.applyList (t.eval (fun _ => ⊥)) (List.replicate n ⊤) = ⊥ := by
    simpa only [HeadResult.eval, HeadExpr.evalStack, HeadExpr.eval_mapVars,
      HeadExpr.eval, Sum.elim_inl, Sum.elim_inr, Behavior.applyList_bot,
      List.map_ofFn, Function.comp_def, List.ofFn_const] using hh.symm
  exact (Behavior.applyList_top_eq_bot_iff n _).mp hb

theorem HeadExpr.hasHead_iff_top_ne_bot {α : Type} (t : HeadExpr α) :
    t.HasHead ↔ t.eval (fun _ => ⊤) ≠ ⊥ := by
  constructor
  · rintro ⟨n, result, h⟩
    have hb := h.bound (fun _ => ⊤)
    have hr : result.eval (Sum.elim (fun _ => ⊤) (fun _ => ⊤)) = ⊤ := by
      cases result with
      | top => rfl
      | var a args => cases a <;> exact Behavior.applyList_top _
    rw [hr] at hb
    intro he
    rw [he, Behavior.applyList_bot] at hb
    exact top_ne_bot (hb.antisymm _root_.bot_le)
  · intro ht
    have hc : Converges t.eraseTop := by
      apply (Behavior.converges_iff_ne_bot _).mpr
      rwa [← t.eval_top_eq_eraseTop]
    obtain ⟨n, hn⟩ := hc
    have hh : Succeeds (t.mapVars (Sum.inl : α → α ⊕ Fin n)).eraseTop
        ((List.ofFn (fun i : Fin n => HeadExpr.var (Sum.inr i : α ⊕ Fin n))).map
          HeadExpr.eraseTop) := by
      simpa only [HeadExpr.eraseTop_mapVars, List.map_ofFn, Function.comp_def,
        HeadExpr.eraseTop, List.ofFn_const] using hn
    obtain ⟨result, hr⟩ := HeadExposure.of_succeeds hh
    exact ⟨n, result, hr⟩

/-- This is a mathematical divergence premise, not fuel exhaustion. -/
theorem HeadExpr.no_head_diverges {α : Type} (t : HeadExpr α) (hn : ¬ t.HasHead)
    (env : α → Behavior) : t.eval env = ⊥ := by
  have ht : t.eval (fun _ => ⊤) = ⊥ := by
    by_contra h
    exact hn (t.hasHead_iff_top_ne_bot.mpr h)
  exact ((t.eval_mono (fun _ => _root_.le_top)).trans_eq ht).antisymm _root_.bot_le

end Hstar.Observation
