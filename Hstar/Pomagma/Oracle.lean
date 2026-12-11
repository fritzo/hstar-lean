module

public import Hstar.Oracle.QLess
import Mathlib.Data.Fintype.Order
import Hstar.Oracle.Transfer

/-!
# The SKJO model of Horn-clause oracle rules

Classes are `OTerm`s over the completed oracle, read through
`meaning qlessTable`. This module interprets the relations of a Horn-rule
forward-chaining prover's theory language and proves one theorem per rule
of the proposed `oracle.theory`:

```
LESS t u    meaning t <= meaning u
EQUAL t u   meaning t = meaning u
CLOSED t    meaning t = embed b for some behavior b
```

`QUOTE` is applied only to CLOSED classes, whose meaning is a behavior, so the
quoting rules reduce to the behavior-level laws in `ExtensionalCodes`.
-/

@[expose] public noncomputable section

namespace Hstar.PomagmaOracle

open Observation Observation.Behavior
open Hstar.Plotkin (idB)
open Hstar.Quoting (QUOTE CODE CODE_top CODE_QUOTE_pair QUOTE_injective)
open Hstar.QLess

local notation "TOP" => (Top.top : Behavior)

/-- The meaning of an SKJO class. -/
abbrev M (t : OTerm) : Completion := meaning qlessTable t

def LESS (t u : OTerm) : Prop := M t ≤ M u
def NLESS (t u : OTerm) : Prop := ¬ LESS t u
def EQUAL (t u : OTerm) : Prop := M t = M u
def CLOSED (t : OTerm) : Prop := ∃ b, M t = Completion.embed b

/-- `QLESS` as a class. -/
abbrev qless : OTerm := .oracle

/-- `APP x y`. -/
abbrev APP (x y : OTerm) : OTerm := .app x y

/-- A behavior as a class. -/
abbrev K (b : Behavior) : OTerm := .const b

theorem M_K (b : Behavior) : M (K b) = Completion.embed b := OTerm.osem_const b

theorem closed_const (b : Behavior) : CLOSED (K b) := ⟨b, M_K b⟩

/-- `CLOSED x  CLOSED y / CLOSED APP x y`, for behavior constants. -/
theorem closed_app_const (f x : Behavior) : CLOSED (APP (K f) (K x)) :=
  ⟨app f x, by simp [M, OTerm.osem, OTerm.interp]⟩

/-- A CLOSED class can be replaced by its witness inside any term. -/
theorem M_app_congr_right {f t u : OTerm} (h : M t = M u) : M (APP f t) = M (APP f u) :=
  le_antisymm (OTerm.osem_app_le (directed_approx _) le_rfl h.le)
    (OTerm.osem_app_le (directed_approx _) le_rfl h.ge)

theorem M_app_congr_left {f g t : OTerm} (h : M f = M g) : M (APP f t) = M (APP g t) :=
  le_antisymm (OTerm.osem_app_le (directed_approx _) h.le le_rfl)
    (OTerm.osem_app_le (directed_approx _) h.ge le_rfl)

/-- `CLOSED x  CLOSED y / CLOSED APP x y` over SKJO classes. -/
theorem rule_closed_app {t u : OTerm} (ht : CLOSED t) (hu : CLOSED u) : CLOSED (APP t u) := by
  obtain ⟨b, hb⟩ := ht
  obtain ⟨c, hc⟩ := hu
  obtain ⟨d, hd⟩ := closed_app_const b c
  refine ⟨d, ?_⟩
  rw [M_app_congr_left (t := u) (hb.trans (M_K b).symm),
    M_app_congr_right (f := K b) (hc.trans (M_K c).symm), hd]

/-! ## quoting.theory -/

theorem M_K_app (f x : Behavior) : M (APP (K f) (K x)) = Completion.embed (app f x) := by
  simp [M, OTerm.osem, OTerm.interp]

/-- `CLOSED x / EQUAL APP EVAL QUOTE x x`. -/
theorem rule_eval_QUOTE (x : Behavior) : EQUAL (APP (K Quoting.EVAL) (K (QUOTE x))) (K x) := by
  unfold EQUAL
  rw [M_K_app, Quoting.EVAL_QUOTE, M_K]

/-- `CLOSED x / FIXES CODE QUOTE x`. -/
theorem rule_code_QUOTE (x : Behavior) : EQUAL (APP (K CODE) (K (QUOTE x))) (K (QUOTE x)) := by
  unfold EQUAL
  rw [M_K_app, Quoting.CODE_QUOTE, M_K]

/-- `CLOSED x / NLESS QUOTE x BOT`. -/
theorem rule_QUOTE_nless_bot (x : Behavior) : NLESS (K (QUOTE x)) (K ⊥) := by
  unfold NLESS LESS
  rw [M_K, M_K, Completion.embed_le_iff]
  exact Quoting.not_QUOTE_le_bot x

/-- `CLOSED x / NLESS TOP QUOTE x`. -/
theorem rule_top_nless_QUOTE (x : Behavior) : NLESS (K TOP) (K (QUOTE x)) := by
  unfold NLESS LESS
  rw [M_K, M_K, Completion.embed_le_iff]
  exact Quoting.not_top_le_QUOTE x

/-- `CLOSED x  CLOSED y  LESS QUOTE x QUOTE y / EQUAL x y`. -/
theorem rule_QUOTE_flat {x y : Behavior} (h : LESS (K (QUOTE x)) (K (QUOTE y))) : EQUAL (K x) (K y) := by
  unfold LESS EQUAL at *
  rw [M_K, M_K, Completion.embed_le_iff, Quoting.QUOTE_le_QUOTE_iff] at h
  rw [h]

/-- `CLOSED x  CLOSED y  NLESS x y / EQUAL APP CODE JOIN QUOTE x QUOTE y TOP`. -/
theorem rule_code_pair {x y : Behavior} (h : NLESS (K x) (K y)) :
    EQUAL (APP (K CODE) (K (QUOTE x ⊔ QUOTE y))) (K TOP) := by
  have hxy : x ≠ y := by
    rintro rfl
    exact h le_rfl
  unfold EQUAL
  rw [M_K_app, CODE_QUOTE_pair hxy, M_K]

/-! ## oracle.theory -/

theorem M_ask (x y : Behavior) : M (APP (APP qless (K x)) (K y)) = QLESS x y := rfl

/-- `CLOSED a  CLOSED m  LESS a APP m QLESS / EQUAL APP APP QLESS QUOTE a QUOTE m I`. -/
theorem rule_qless_pass (a m : Behavior)
    (h : LESS (K a) (APP (K m) qless)) :
    EQUAL (APP (APP qless (K (QUOTE a))) (K (QUOTE m))) (K idB) := by
  classical
  unfold EQUAL LESS at *
  rw [M_ask, QLESS_QUOTE, M_K]
  rw [M_K] at h
  unfold verdict
  exact congrArg Completion.embed (ite_eq_left_iff.mpr fun hn => absurd h hn)

/-- `CLOSED a  CLOSED m  NLESS a APP m QLESS / EQUAL APP APP QLESS QUOTE a QUOTE m BOT`. -/
theorem rule_qless_fail (a m : Behavior)
    (h : NLESS (K a) (APP (K m) qless)) :
    EQUAL (APP (APP qless (K (QUOTE a))) (K (QUOTE m))) (K ⊥) := by
  classical
  unfold EQUAL NLESS LESS at *
  rw [M_ask, QLESS_QUOTE, M_K]
  rw [M_K] at h
  unfold verdict
  exact congrArg Completion.embed (ite_eq_right_iff.mpr fun hp => absurd hp h)

/-- `CLOSED a  CLOSED m / LESS APP APP QLESS QUOTE a QUOTE m I`. -/
theorem rule_qless_le_I (a m : Behavior) :
    LESS (APP (APP qless (K (QUOTE a))) (K (QUOTE m))) (K idB) := by
  unfold LESS
  rw [M_ask, M_K]
  exact QLESS_QUOTE_le a m

/-- `CLOSED a  CLOSED m / CLOSED APP APP QLESS QUOTE a QUOTE m`. -/
theorem rule_qless_closed (a m : Behavior) :
    CLOSED (APP (APP qless (K (QUOTE a))) (K (QUOTE m))) :=
  QLESS_QUOTE_closed a m

/-- A class whose every application to a code means `embed b` is `K b`
applied, when `b` absorbs arguments. -/
theorem M_eq_of_apps {t : OTerm} {b : Behavior} (hb : ∀ c, app b c = b)
    (h : ∀ c : Code, M (APP t (K (ofCode c))) = Completion.embed b) : EQUAL t (K b) := by
  have hX := directed_approx qlessTable
  unfold EQUAL
  apply le_antisymm
  · refine (OTerm.osem_le_iff_app hX _ _).mpr fun c => (h c).le.trans ?_
    simp [OTerm.osem, OTerm.interp, hb]
  · rw [M_K]
    refine (OTerm.embed_le_osem_iff hX b t).mpr fun c => ?_
    rw [hb]
    exact (h c).ge

/-- `EQUAL APP QLESS BOT BOT`. -/
theorem rule_qless_bot : EQUAL (APP qless (K ⊥)) (K ⊥) :=
  M_eq_of_apps bot_apply fun c => by rw [M_ask, QLESS_bot_left, embed_bot]

/-- `EQUAL APP QLESS TOP TOP`. -/
theorem rule_qless_top : EQUAL (APP qless (K TOP)) (K TOP) :=
  M_eq_of_apps top_apply fun _ => QLESS_top_left _

/-- `CLOSED a / EQUAL APP APP QLESS QUOTE a BOT BOT`. -/
theorem rule_qless_QUOTE_bot (a : Behavior) : EQUAL (APP (APP qless (K (QUOTE a))) (K ⊥)) (K ⊥) := by
  unfold EQUAL
  rw [M_ask, QLESS_QUOTE_bot_right, M_K, embed_bot]

/-- `CLOSED a / EQUAL APP APP QLESS QUOTE a TOP TOP`. -/
theorem rule_qless_QUOTE_top (a : Behavior) : EQUAL (APP (APP qless (K (QUOTE a))) (K TOP)) (K TOP) := by
  unfold EQUAL
  rw [M_ask, QLESS_QUOTE_error_right a CODE_top, M_K]

/-- `CLOSED a  CLOSED b  NLESS a b / EQUAL APP QLESS JOIN QUOTE a QUOTE b TOP`. -/
theorem rule_qless_pair (a b : Behavior) (h : NLESS (K a) (K b)) :
    EQUAL (APP qless (K (QUOTE a ⊔ QUOTE b))) (K TOP) := by
  have hab : a ≠ b := by
    rintro rfl
    exact h le_rfl
  exact M_eq_of_apps top_apply fun c => QLESS_QUOTE_pair_left hab _

/-- `NLESS I BOT` holds in the model. -/
theorem nless_I_bot : NLESS (K idB) (K ⊥) := by
  unfold NLESS LESS
  rw [M_K, M_K, Completion.embed_le_iff, le_bot_iff]
  exact Hstar.Plotkin.idB_ne_bot

/-! ## Finite-type case splits -/

open Hstar.TestingLogic (IsSemi isSemi_rawSemi)

/-- A supremum of semiboolean values is attained. -/
theorem iSup_embed_semi {ι : Sort*} (v : ι → Behavior) (hv : ∀ i, IsSemi (v i)) :
    ⨆ i, Completion.embed (v i) = Completion.embed ⊥ ∨
      ⨆ i, Completion.embed (v i) = Completion.embed idB ∨
      ⨆ i, Completion.embed (v i) = Completion.embed TOP := by
  by_cases hT : ∃ i, v i = TOP
  · obtain ⟨i, hi⟩ := hT
    refine Or.inr (Or.inr (le_antisymm
      (iSup_le fun j => (Completion.embed_le_iff _ _).mpr _root_.le_top) ?_))
    rw [← hi]
    exact le_iSup (fun j => Completion.embed (v j)) i
  · by_cases hI : ∃ i, v i = idB
    · obtain ⟨i, hi⟩ := hI
      refine Or.inr (Or.inl (le_antisymm (iSup_le fun j => ?_) ?_))
      · rcases hv j with h | h | h
        · rw [h, Completion.embed_le_iff]
          exact _root_.bot_le
        · rw [h]
        · exact absurd ⟨j, h⟩ hT
      · rw [← hi]
        exact le_iSup (fun j => Completion.embed (v j)) i
    · refine Or.inl (le_antisymm (iSup_le fun j => ?_) (Completion.embed_bot_le _))
      rcases hv j with h | h | h
      · rw [h]
      · exact absurd ⟨j, h⟩ hI
      · exact absurd ⟨j, h⟩ hT

/-- `FIXES SEMI t / t = BOT or t = I or t = TOP`, over SKJO classes. -/
theorem rule_semi_cases {t : OTerm} (h : EQUAL (APP (K rawSemi) t) t) :
    EQUAL t (K ⊥) ∨ EQUAL t (K idB) ∨ EQUAL t (K TOP) := by
  unfold EQUAL at *
  rw [← h, M_K, M_K, M_K]
  exact iSup_embed_semi _ fun _ => isSemi_rawSemi _

/-- A directed family with finitely many values has an attained supremum. -/
theorem exists_iSup_embed_eq {ι : Sort*} [Nonempty ι] {v : ι → Behavior}
    (hv : Directed (· ≤ ·) v) (hfin : (Set.range v).Finite) :
    ∃ i, ⨆ j, Completion.embed (v j) = Completion.embed (v i) := by
  have : Finite (Set.range v) := hfin.to_subtype
  obtain ⟨z, hz⟩ := hv.finite_le (fun b : Set.range v => b.2.choose)
  refine ⟨z, le_antisymm (iSup_le fun j => ?_) (le_iSup (fun j => Completion.embed (v j)) z)⟩
  rw [Completion.embed_le_iff]
  have h := hz ⟨v j, j, rfl⟩
  rwa [(⟨v j, j, rfl⟩ : Set.range v).2.choose_spec] at h

/-- Case splits over a finite type: if a closure `T` has finitely many fixed
points, then every SKJO class fixed by `T` is CLOSED, with one of those
fixed points as its value. This covers SEMI, BOOL and the other finite types
of types.theory. -/
theorem rule_finite_type {T : Behavior} (hT : TypeConstruction.IsClosure T)
    (hfin : {b | app T b = b}.Finite) {t : OTerm} (h : EQUAL (APP (K T) t) t) :
    ∃ b, app T b = b ∧ EQUAL t (K b) := by
  unfold EQUAL at *
  rw [← h]
  have hv : Directed (· ≤ ·) fun F => app T (OTerm.interp (approx qlessTable F) t) :=
    Directed.mono_comp (· ≤ ·) (fun _ _ hxy => app_mono le_rfl hxy)
      (OTerm.directed_interp (directed_approx _) t)
  have hrange : Set.range (fun F => app T (OTerm.interp (approx qlessTable F) t)) ⊆
      {b | app T b = b} := by
    rintro _ ⟨F, rfl⟩
    exact hT.idempotent _
  obtain ⟨i, hi⟩ := exists_iSup_embed_eq hv (hfin.subset hrange)
  exact ⟨_, hT.idempotent _, by rw [M_K]; exact hi⟩

theorem finite_bool_fixed : {b | app boolCast b = b}.Finite := by
  refine (Set.toFinite ({⊥, Algebra.denote .k, falseSelector, TOP} : Set Behavior)).subset ?_
  intro b hb
  rcases (boolCast_fixed_iff b).mp hb with rfl | rfl | rfl | rfl <;> simp

/-- `FIXES BOOL t / t = BOT or t = K or t = F or t = TOP`, over SKJO classes. -/
theorem rule_bool_cases {t : OTerm} (h : EQUAL (APP (K boolCast) t) t) :
    EQUAL t (K ⊥) ∨ EQUAL t (K (Algebra.denote .k)) ∨ EQUAL t (K falseSelector) ∨
      EQUAL t (K TOP) := by
  obtain ⟨b, hb, ht⟩ := rule_finite_type
    (TypeConstruction.isClosure_of_extensive_idempotent boolCast_extensive boolCast_idempotent)
    finite_bool_fixed h
  rcases (boolCast_fixed_iff b).mp hb with rfl | rfl | rfl | rfl
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr (Or.inl ht))
  · exact Or.inr (Or.inr (Or.inr ht))

/-! ## Transferred reflection rules -/

/-- `LESS APP f TOP BOT / LESS f BOT` over SKJO classes. -/
theorem rule_bot_reflect {f : OTerm} (h : LESS (APP f (K TOP)) (K ⊥)) : LESS f (K ⊥) := by
  unfold LESS at *
  rw [M_K] at *
  exact OTerm.osem_le_embed_bot_of_app_top (directed_approx _) h

/-- `LESS TOP APP f BOT / LESS TOP f` over SKJO classes. -/
theorem rule_top_reflect {f : OTerm} (h : LESS (K TOP) (APP f (K ⊥))) : LESS (K TOP) f := by
  unfold LESS at *
  rw [M_K] at *
  exact OTerm.embed_top_le_osem_of_app_bot (directed_approx _) h

/-- `COMP f g = B f g`. -/
abbrev COMP (f g : OTerm) : OTerm := APP (APP (K (Algebra.denote .b)) f) g

theorem M_comp_apply (f g x : OTerm) : M (APP (COMP f g) x) = M (APP f (APP g x)) := by
  apply le_antisymm <;> refine OTerm.osem_le_of_forall_interp fun o => le_of_eq ?_
  · exact Algebra.b_apply (D := Behavior) _ _ _
  · exact (Algebra.b_apply (D := Behavior) _ _ _).symm

/-- `LESS TOP COMP f g  LESS APP g BOT BOT / LESS TOP f`. -/
theorem rule_comp_top {f g : OTerm} (h1 : LESS (K TOP) (COMP f g))
    (h2 : LESS (APP g (K ⊥)) (K ⊥)) : LESS (K TOP) f := by
  have hX := directed_approx qlessTable
  apply rule_top_reflect
  unfold LESS at *
  calc M (K TOP) = M (APP (K TOP) (K ⊥)) := by simp [M, OTerm.osem, OTerm.interp, top_apply]
    _ ≤ M (APP (COMP f g) (K ⊥)) := OTerm.osem_app_le hX h1 le_rfl
    _ = M (APP f (APP g (K ⊥))) := M_comp_apply _ _ _
    _ ≤ M (APP f (K ⊥)) := OTerm.osem_app_le hX le_rfl h2

/-- `LESS COMP f g BOT  LESS TOP APP g TOP / LESS f BOT`. -/
theorem rule_comp_bot {f g : OTerm} (h1 : LESS (COMP f g) (K ⊥))
    (h2 : LESS (K TOP) (APP g (K TOP))) : LESS f (K ⊥) := by
  have hX := directed_approx qlessTable
  apply rule_bot_reflect
  unfold LESS at *
  calc M (APP f (K TOP)) ≤ M (APP f (APP g (K TOP))) := OTerm.osem_app_le hX le_rfl h2
    _ = M (APP (COMP f g) (K TOP)) := (M_comp_apply _ _ _).symm
    _ ≤ M (APP (K ⊥) (K TOP)) := OTerm.osem_app_le hX h1 le_rfl
    _ = M (K ⊥) := by simp [M, OTerm.osem, OTerm.interp, bot_apply]

/-- `SUBS f g = S f g`. -/
abbrev SUBS (f g : OTerm) : OTerm := APP (APP (K (Algebra.denote .s)) f) g

theorem M_subs_apply (f g x : OTerm) : M (APP (SUBS f g) x) = M (APP (APP f x) (APP g x)) := by
  apply le_antisymm <;> refine OTerm.osem_le_of_forall_interp fun o => le_of_eq ?_
  · exact Algebra.s_apply (D := Behavior) _ _ _
  · exact (Algebra.s_apply (D := Behavior) _ _ _).symm

/-- `LESS TOP SUBS f g  LESS APP g BOT BOT / LESS TOP f`. -/
theorem rule_subs_top {f g : OTerm} (h1 : LESS (K TOP) (SUBS f g))
    (h2 : LESS (APP g (K ⊥)) (K ⊥)) : LESS (K TOP) f := by
  have hX := directed_approx qlessTable
  apply rule_top_reflect
  apply rule_top_reflect
  unfold LESS at *
  calc M (K TOP) = M (APP (K TOP) (K ⊥)) := by simp [M, OTerm.osem, OTerm.interp, top_apply]
    _ ≤ M (APP (SUBS f g) (K ⊥)) := OTerm.osem_app_le hX h1 le_rfl
    _ = M (APP (APP f (K ⊥)) (APP g (K ⊥))) := M_subs_apply _ _ _
    _ ≤ M (APP (APP f (K ⊥)) (K ⊥)) := OTerm.osem_app_le hX le_rfl h2

/-- `LESS SUBS f g BOT  LESS TOP APP g TOP / LESS f BOT`. -/
theorem rule_subs_bot {f g : OTerm} (h1 : LESS (SUBS f g) (K ⊥))
    (h2 : LESS (K TOP) (APP g (K TOP))) : LESS f (K ⊥) := by
  have hX := directed_approx qlessTable
  apply rule_bot_reflect
  apply rule_bot_reflect
  unfold LESS at *
  calc M (APP (APP f (K TOP)) (K TOP)) ≤ M (APP (APP f (K TOP)) (APP g (K TOP))) :=
        OTerm.osem_app_le hX le_rfl h2
    _ = M (APP (SUBS f g) (K TOP)) := (M_subs_apply _ _ _).symm
    _ ≤ M (APP (K ⊥) (K TOP)) := OTerm.osem_app_le hX h1 le_rfl
    _ = M (K ⊥) := by simp [M, OTerm.osem, OTerm.interp, bot_apply]

/-- `TRAN f x = C f x`. -/
abbrev TRAN (f x : OTerm) : OTerm := APP (APP (K (Algebra.denote .c)) f) x

/-- `W f`. -/
abbrev WW (f : OTerm) : OTerm := APP (K (Algebra.denote .w)) f

theorem M_tran_apply (f x y : OTerm) : M (APP (TRAN f x) y) = M (APP (APP f y) x) := by
  apply le_antisymm <;> refine OTerm.osem_le_of_forall_interp fun o => le_of_eq ?_
  · exact Algebra.c_apply (D := Behavior) _ _ _
  · exact (Algebra.c_apply (D := Behavior) _ _ _).symm

theorem M_w_apply (f x : OTerm) : M (APP (WW f) x) = M (APP (APP f x) x) := by
  apply le_antisymm <;> refine OTerm.osem_le_of_forall_interp fun o => le_of_eq ?_
  · exact Algebra.w_apply (D := Behavior) _ _
  · exact (Algebra.w_apply (D := Behavior) _ _).symm

theorem M_top_apply (x : OTerm) : M (APP (K TOP) x) = M (K TOP) := by
  simp [M, OTerm.osem, OTerm.interp, top_apply]

theorem M_bot_apply (x : OTerm) : M (APP (K ⊥) x) = M (K ⊥) := by
  simp [M, OTerm.osem, OTerm.interp, bot_apply]

/-- `LESS TOP TRAN f BOT / LESS TOP f`. -/
theorem rule_tran_top {f : OTerm} (h : LESS (K TOP) (TRAN f (K ⊥))) : LESS (K TOP) f := by
  apply rule_top_reflect
  apply rule_top_reflect
  unfold LESS at *
  rw [← M_tran_apply, ← M_top_apply (K ⊥)]
  exact OTerm.osem_app_le (directed_approx _) h le_rfl

/-- `LESS TRAN f TOP BOT / LESS f BOT`. -/
theorem rule_tran_bot {f : OTerm} (h : LESS (TRAN f (K TOP)) (K ⊥)) : LESS f (K ⊥) := by
  apply rule_bot_reflect
  apply rule_bot_reflect
  unfold LESS at *
  rw [← M_tran_apply, ← M_bot_apply (K TOP)]
  exact OTerm.osem_app_le (directed_approx _) h le_rfl

/-- `LESS TOP APP W f / LESS TOP f`. -/
theorem rule_w_top {f : OTerm} (h : LESS (K TOP) (WW f)) : LESS (K TOP) f := by
  apply rule_top_reflect
  apply rule_top_reflect
  unfold LESS at *
  rw [← M_w_apply, ← M_top_apply (K ⊥)]
  exact OTerm.osem_app_le (directed_approx _) h le_rfl

/-- `LESS APP W f BOT / LESS f BOT`. -/
theorem rule_w_bot {f : OTerm} (h : LESS (WW f) (K ⊥)) : LESS f (K ⊥) := by
  apply rule_bot_reflect
  apply rule_bot_reflect
  unfold LESS at *
  rw [← M_w_apply, ← M_bot_apply (K TOP)]
  exact OTerm.osem_app_le (directed_approx _) h le_rfl

/-- The types.theory extensionality rule for BOOL over SKJO classes:
`LESS APP f a APP g a` for `a` in `TOP, K, F, BOT` gives
`LESS COMP f BOOL COMP g BOOL`. -/
theorem rule_bool_ext {f g : OTerm}
    (htop : LESS (APP f (K TOP)) (APP g (K TOP)))
    (hk : LESS (APP f (K (Algebra.denote .k))) (APP g (K (Algebra.denote .k))))
    (hf : LESS (APP f (K falseSelector)) (APP g (K falseSelector)))
    (hbot : LESS (APP f (K ⊥)) (APP g (K ⊥))) :
    LESS (COMP f (K boolCast)) (COMP g (K boolCast)) := by
  unfold LESS at *
  refine (OTerm.osem_le_iff_app (directed_approx _) _ _).mpr fun c => ?_
  change M (APP (COMP f (K boolCast)) (K (ofCode c))) ≤ M (APP (COMP g (K boolCast)) (K (ofCode c)))
  rw [M_comp_apply, M_comp_apply]
  have hb : M (APP (K boolCast) (K (ofCode c))) = M (K (app boolCast (ofCode c))) := by
    simp [M, OTerm.osem, OTerm.interp]
  rw [M_app_congr_right hb, M_app_congr_right hb]
  rcases (boolCast_fixed_iff _).mp (boolCast_idempotent (ofCode c)) with h | h | h | h <;>
    rw [h] <;> assumption

/-- Extensionality over a closure type: if `f` and `g` agree in order on
every fixed point of `T`, then `LESS COMP f T COMP g T` over SKJO classes. -/
theorem rule_type_ext {T : Behavior} (hT : TypeConstruction.IsClosure T) {f g : OTerm}
    (h : ∀ b, app T b = b → LESS (APP f (K b)) (APP g (K b))) :
    LESS (COMP f (K T)) (COMP g (K T)) := by
  refine (OTerm.osem_le_iff_app (directed_approx _) _ _).mpr fun c => ?_
  change M (APP (COMP f (K T)) (K (ofCode c))) ≤ M (APP (COMP g (K T)) (K (ofCode c)))
  rw [M_comp_apply, M_comp_apply]
  have hb : M (APP (K T) (K (ofCode c))) = M (K (app T (ofCode c))) := by
    simp [M, OTerm.osem, OTerm.interp]
  rw [M_app_congr_right hb, M_app_congr_right hb]
  exact h _ (hT.idempotent _)

end Hstar.PomagmaOracle
