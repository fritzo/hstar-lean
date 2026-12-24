module

public import Hstar.Pomagma.CompletedQuotient
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Representation
import Hstar.Oracle.Semi

/-!
# Completed flat Lean syntax quotient extending hybrid structural codes

Extends `Hstar.Pomagma.CompletedHybridCodes` (`CODE`) directly with a disjoint
atom branch inside `INL (INL (INL _))` via `tri3 (natCode n)`, avoiding any
collision with `QBOT` (`K`), `QTOP` (`F`), or `INR` literals.

Semiset packing `pack E = ⨆ c ∈ E, BOX c.code` reuses `SAPP` from
`Hstar.Pomagma.CompletedQuotient` directly, yielding concrete identities:
- `LEANQUOTE = COMP LEANCLOSE BOX`
- `LAPP = COMP (B LEANCLOSE) SAPP`
- `LI = LEANQUOTE (INR I)`, ..., `LTRUE = LK`, `LFALSE = LEANQUOTE (INR F)`

together with all extensional combinator, quotient, evaluation, proposition,
bridge, and closedness (`Completed.Closed`) laws.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedLean

open Hstar
open Hstar.Observation
open Hstar.Observation.Completion
open Hstar.ClosedLambda
open Hstar.Pomagma
open Hstar.Pomagma.CompletedHybridCodes
open Hstar.Pomagma.CompletedQuotient

local notation "ap" => Behavior.app
local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector
local notation "S" => embed (Algebra.denote Term.s)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "BOX" => embed (Algebra.denote Term.box)
local notation "INL" => embed (Algebra.denote Term.inl)
local notation "INR" => embed (Algebra.denote Term.inr)

/-! ## Basic completion helpers -/

private theorem embed_bot_eq : BOT = (⊥ : Completion) :=
  le_antisymm (Completion.embed_bot_le ⊥) _root_.bot_le

private theorem embed_top_eq : TOP = (Top.top : Completion) :=
  le_antisymm _root_.le_top (Completion.le_embed_top (Top.top : Completion))

private theorem embed_inj {a b : Behavior} (h : embed a = embed b) : a = b :=
  le_antisymm ((Completion.embed_le_iff a b).mp h.le) ((Completion.embed_le_iff b a).mp h.ge)

private theorem b_apply (f g x : Completion) :
    app (app (app B f) g) x = app f (app g x) :=
  Completion.comp_apply f g x

private theorem box_apply (x f : Completion) : app (app BOX x) f = app f x := by
  approximate_completion
  exact Behavior.box_apply _ _

private theorem app_embed_iSup_left {ι : Sort*} (x : ι → Completion) (b : Behavior) :
    app (⨆ i, x i) (embed b) = ⨆ i, app (x i) (embed b) := by
  refine le_antisymm ?_ (iSup_le fun i => Completion.app_mono (le_iSup x i) le_rfl)
  induction b using Quotient.inductionOn with | h c =>
  have cons (v : Completion) (ts : List Code) :
      c :: ts ∈ v.carrier ↔ ts ∈ (app v (embed (Behavior.ofCode c))).carrier := by
    rw [Completion.app_left, Completion.mem_iSup]
    constructor
    · intro ht
      obtain ⟨d, hd, hv⟩ := v.covered ht
      exact ⟨⟨d, hv⟩, (Behavior.mem_traces_app _ _ _).mpr hd⟩
    · rintro ⟨d, hd⟩
      exact d.property ((Behavior.mem_traces_app _ _ _).mp hd)
  intro ts hts
  change ts ∈ (app (⨆ i, x i) (embed (Behavior.ofCode c))).carrier at hts
  rw [← cons] at hts
  rw [Completion.mem_iSup] at hts ⊢
  rcases hts with ⟨i, hi⟩
  exact ⟨i, (cons (x i) ts).mp hi⟩

private theorem app_iSup_left {ι : Sort*} (x : ι → Completion) (y : Completion) :
    app (⨆ i, x i) y = ⨆ i, app (x i) y := by
  refine le_antisymm ?_ (iSup_le fun i => Completion.app_mono (le_iSup x i) le_rfl)
  have hright (u : Completion) : app u y = ⨆ b : Completion.Below y, app u (embed b.val) := by
    refine le_antisymm ?_ (iSup_le fun b => Completion.app_mono le_rfl b.property)
    refine iSup_le fun a => iSup_le fun b => le_iSup_of_le b ?_
    exact Completion.embed_app_le a.property le_rfl
  rw [hright]
  refine iSup_le fun b => ?_
  rw [app_embed_iSup_left]
  exact iSup_le fun i => le_iSup_of_le i (Completion.app_mono le_rfl b.property)

private theorem identity_ne_bot_behavior : (Algebra.denote .identity : Behavior) ≠ ⊥ := by
  intro h
  have ht := congrArg (fun f => ap f (Top.top : Behavior)) h
  rw [Behavior.identity_apply, Behavior.bot_apply] at ht
  exact Behavior.bot_ne_top ht.symm

private theorem identity_ne_bot : I ≠ (⊥ : Completion) := by
  intro h
  exact identity_ne_bot_behavior (embed_inj (h.trans embed_bot_eq.symm))

private theorem qapp_pure (x y : Behavior) :
    ap (ap QAPP x) y = Behavior.inl (Behavior.inr (Algebra.pair x y)) := by
  have h := qapp_apply (embed x) (embed y)
  simp only [Completion.app_embed] at h
  exact embed_inj h

private theorem qjoin_pure (x y : Behavior) :
    ap (ap QJOIN x) y = Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair x y))) := by
  have h := qjoin_apply (embed x) (embed y)
  simp only [Completion.app_embed] at h
  exact embed_inj h

/-! ## Literal normal forms `LeanLit` and exact separation -/

/-- Six closed pure beta-normal combinator literals `{I, K, F, S, B, C}`. -/
inductive LeanLit : Type where
  | i | k | f | s | b | c
  deriving DecidableEq

/-- Closed SKJ term corresponding to each `LeanLit`. -/
def LeanLit.term : LeanLit → Term
  | .i => .identity
  | .k => .k
  | .f => .app .k .identity
  | .s => .s
  | .b => .b
  | .c => .c

/-- Behavior denotation of each `LeanLit`. -/
def LeanLit.behavior (x : LeanLit) : Behavior :=
  Algebra.denote x.term

/-- Embed the 3-element hybrid literal basis `{I, K, F}` into `LeanLit`. -/
def LeanLit.ofIkf : Fin 3 → LeanLit
  | ⟨0, _⟩ => .i
  | ⟨1, _⟩ => .k
  | ⟨2, _⟩ => .f

/-- Closed pure beta-normal form for each `LeanLit`. -/
def LeanLit.pureNormal : LeanLit → Hstar.Oracle.PureNormal 0
  | .i => .lam (.head 0 .nil)
  | .k => .lam (.lam (.head 1 .nil))
  | .f => .lam (.lam (.head 0 .nil))
  | .s => .lam (.lam (.lam (.head 2 (.cons (.head 0 .nil)
      (.cons (.head 1 (.cons (.head 0 .nil) .nil)) .nil)))))
  | .b => .lam (.lam (.lam (.head 2 (.cons (.head 1 (.cons (.head 0 .nil) .nil)) .nil))))
  | .c => .lam (.lam (.lam (.head 2 (.cons (.head 0 .nil) (.cons (.head 1 .nil) .nil)))))

theorem LeanLit.pureNormal_denote (x : LeanLit) :
    x.pureNormal.denote Fin.elim0 = x.behavior := by
  cases x with
  | i =>
    apply Behavior.ext; intro a
    rw [pureNormal, Hstar.Oracle.PureNormal.denote_lam_apply, Hstar.Oracle.PureNormal.denote_head]
    exact (Behavior.identity_apply a).symm
  | k =>
    apply Behavior.ext; intro a; apply Behavior.ext; intro b
    rw [pureNormal, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_lam_apply, Hstar.Oracle.PureNormal.denote_head]
    exact (Behavior.k_apply a b).symm
  | f =>
    apply Behavior.ext; intro a; apply Behavior.ext; intro b
    rw [pureNormal, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_lam_apply, Hstar.Oracle.PureNormal.denote_head]
    exact (Behavior.falseSelector_apply a b).symm
  | s =>
    apply Behavior.ext; intro f; apply Behavior.ext; intro g; apply Behavior.ext; intro a
    rw [pureNormal, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_lam_apply, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_head]
    exact (Algebra.s_apply (D := Behavior) f g a).symm
  | b =>
    apply Behavior.ext; intro f; apply Behavior.ext; intro g; apply Behavior.ext; intro a
    rw [pureNormal, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_lam_apply, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_head]
    exact (Algebra.b_apply (D := Behavior) f g a).symm
  | c =>
    apply Behavior.ext; intro f; apply Behavior.ext; intro a; apply Behavior.ext; intro b
    rw [pureNormal, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_lam_apply, Hstar.Oracle.PureNormal.denote_lam_apply,
      Hstar.Oracle.PureNormal.denote_head]
    exact (Algebra.c_apply (D := Behavior) f a b).symm

theorem ikf_encode_eq (i : Fin 3) :
    Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i = (LeanLit.ofIkf i).behavior := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact LeanLit.pureNormal_denote .i
  | 1 => exact LeanLit.pureNormal_denote .k
  | 2 => exact LeanLit.pureNormal_denote .f

private theorem b_app_pure (f g x : Behavior) :
    ap (ap (ap (Algebra.denote .b) f) g) x = ap f (ap g x) :=
  Algebra.b_apply (D := Behavior) f g x

private theorem c_app_pure (f x y : Behavior) :
    ap (ap (ap (Algebra.denote .c) f) x) y = ap (ap f y) x :=
  Algebra.c_apply (D := Behavior) f x y

private theorem s_app_pure (f g x : Behavior) :
    ap (ap (ap (Algebra.denote .s) f) g) x = ap (ap f x) (ap g x) :=
  Algebra.s_apply (D := Behavior) f g x

theorem leanLit_behavior_injective : Function.Injective LeanLit.behavior := by
  let iB : Behavior := Algebra.denote .identity
  let kB : Behavior := Algebra.denote .k
  let fB : Behavior := Behavior.falseSelector
  have hIK : iB ≠ kB := by
    intro h
    have h1 := congrArg (fun t => ap (ap t iB) ⊥) h
    rw [Behavior.identity_apply, Behavior.identity_apply, Behavior.k_apply] at h1
    exact identity_ne_bot_behavior h1.symm
  have hIF : iB ≠ fB := by
    intro h
    have h1 := congrArg (fun t => ap (ap t ⊥) iB) h
    rw [Behavior.identity_apply, Behavior.bot_apply, Behavior.falseSelector_apply] at h1
    exact identity_ne_bot_behavior h1.symm
  have hIS : iB ≠ Algebra.denote .s := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t kB) ⊥) iB) h
    rw [Behavior.identity_apply, Behavior.k_apply, s_app_pure, Behavior.k_apply] at h1
    exact identity_ne_bot_behavior h1.symm
  have hIB : iB ≠ Algebra.denote .b := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t (ap kB iB)) ⊥) ⊥) h
    rw [Behavior.identity_apply, Behavior.k_apply, Behavior.identity_apply,
      b_app_pure, Behavior.k_apply] at h1
    exact identity_ne_bot_behavior h1.symm
  have hIC : iB ≠ Algebra.denote .c := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t kB) ⊥) iB) h
    rw [Behavior.identity_apply, Behavior.k_apply, c_app_pure, Behavior.k_apply] at h1
    exact identity_ne_bot_behavior h1.symm
  have hKF : kB ≠ fB := by
    intro h
    have h1 := congrArg (fun t => ap (ap t iB) ⊥) h
    rw [Behavior.k_apply, Behavior.falseSelector_apply] at h1
    exact identity_ne_bot_behavior h1
  have hKS : kB ≠ Algebra.denote .s := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t iB) ⊥) iB) h
    rw [Behavior.k_apply, Behavior.identity_apply, s_app_pure, Behavior.identity_apply,
      Behavior.bot_apply, Behavior.identity_apply] at h1
    exact identity_ne_bot_behavior h1
  have hKB : kB ≠ Algebra.denote .b := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t iB) ⊥) iB) h
    rw [Behavior.k_apply, Behavior.identity_apply, b_app_pure, Behavior.bot_apply,
      Behavior.identity_apply] at h1
    exact identity_ne_bot_behavior h1
  have hKC : kB ≠ Algebra.denote .c := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t iB) ⊥) iB) h
    rw [Behavior.k_apply, Behavior.identity_apply, c_app_pure, Behavior.identity_apply,
      Behavior.identity_apply] at h1
    exact identity_ne_bot_behavior h1
  have hFS : fB ≠ Algebra.denote .s := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t ⊥) iB) iB) h
    rw [Behavior.falseSelector_apply, Behavior.identity_apply, s_app_pure,
      Behavior.bot_apply, Behavior.bot_apply] at h1
    exact identity_ne_bot_behavior h1
  have hFB : fB ≠ Algebra.denote .b := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t ⊥) iB) iB) h
    rw [Behavior.falseSelector_apply, Behavior.identity_apply, b_app_pure,
      Behavior.bot_apply] at h1
    exact identity_ne_bot_behavior h1
  have hFC : fB ≠ Algebra.denote .c := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t ⊥) iB) iB) h
    rw [Behavior.falseSelector_apply, Behavior.identity_apply, c_app_pure,
      Behavior.bot_apply, Behavior.bot_apply] at h1
    exact identity_ne_bot_behavior h1
  have hSB : (Algebra.denote .s : Behavior) ≠ Algebra.denote .b := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap (ap t kB) ⊥) iB) iB) h
    rw [s_app_pure, Behavior.k_apply, Behavior.identity_apply,
      b_app_pure, Behavior.bot_apply, Behavior.k_apply] at h1
    exact identity_ne_bot_behavior h1
  have hSC : (Algebra.denote .s : Behavior) ≠ Algebra.denote .c := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t fB) iB) ⊥) h
    rw [s_app_pure, Behavior.falseSelector_apply, Behavior.identity_apply,
      c_app_pure, Behavior.falseSelector_apply] at h1
    exact identity_ne_bot_behavior h1.symm
  have hBC : (Algebra.denote .b : Behavior) ≠ Algebra.denote .c := by
    intro h
    have h1 := congrArg (fun t => ap (ap (ap t (ap kB iB)) ⊥) ⊥) h
    rw [b_app_pure, Behavior.k_apply, c_app_pure, Behavior.k_apply,
      Behavior.identity_apply] at h1
    exact identity_ne_bot_behavior h1
  intro x y h
  cases x <;> cases y <;> first
    | rfl
    | exact absurd h hIK
    | exact absurd h.symm hIK
    | exact absurd h hIF
    | exact absurd h.symm hIF
    | exact absurd h hIS
    | exact absurd h.symm hIS
    | exact absurd h hIB
    | exact absurd h.symm hIB
    | exact absurd h hIC
    | exact absurd h.symm hIC
    | exact absurd h hKF
    | exact absurd h.symm hKF
    | exact absurd h hKS
    | exact absurd h.symm hKS
    | exact absurd h hKB
    | exact absurd h.symm hKB
    | exact absurd h hKC
    | exact absurd h.symm hKC
    | exact absurd h hFS
    | exact absurd h.symm hFS
    | exact absurd h hFB
    | exact absurd h.symm hFB
    | exact absurd h hFC
    | exact absurd h.symm hFC
    | exact absurd h hSB
    | exact absurd h.symm hSB
    | exact absurd h hSC
    | exact absurd h.symm hSC
    | exact absurd h hBC
    | exact absurd h.symm hBC

private def allLeanLits : List LeanLit := [.i, .k, .f, .s, .b, .c]

private theorem mem_allLeanLits (x : LeanLit) : x ∈ allLeanLits := by
  cases x <;> simp [allLeanLits]

theorem exists_matchLit (x : LeanLit) :
    ∃ sep : Behavior,
      ap sep x.behavior = Algebra.denote .identity ∧
      ∀ y : LeanLit, y ≠ x → ap sep y.behavior = ⊥ := by
  let others : List (Hstar.Oracle.PureNormal 0) :=
    (allLeanLits.filter (· ≠ x)).map LeanLit.pureNormal
  have hdiff : ∀ u ∈ others, u.denote Fin.elim0 ≠ x.pureNormal.denote Fin.elim0 := by
    intro u hu
    simp only [others, List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
    rcases hu with ⟨y, ⟨_, hne⟩, rfl⟩
    rw [LeanLit.pureNormal_denote, LeanLit.pureNormal_denote]
    exact fun heq => hne (leanLit_behavior_injective heq)
  obtain ⟨sep, hself, hoth, _, _⟩ :=
    Hstar.Oracle.BohmSeparation.bohm_separate_finite x.pureNormal others hdiff
  refine ⟨sep, by rwa [LeanLit.pureNormal_denote] at hself, fun y hne => ?_⟩
  have hy : y.pureNormal ∈ others := by
    simp only [others, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨y, ⟨mem_allLeanLits y, hne⟩, rfl⟩
  simpa only [LeanLit.pureNormal_denote] using hoth y.pureNormal hy

/-- Exact-match combinator separating one `LeanLit` from the other five. -/
def matchLit (x : LeanLit) : Behavior :=
  Classical.choose (exists_matchLit x)

theorem matchLit_self (x : LeanLit) :
    ap (matchLit x) x.behavior = Algebra.denote .identity :=
  (Classical.choose_spec (exists_matchLit x)).1

theorem matchLit_ne {x y : LeanLit} (h : y ≠ x) :
    ap (matchLit x) y.behavior = ⊥ :=
  (Classical.choose_spec (exists_matchLit x)).2 y h

/-! ## Flat syntax codes `LeanCode` extending `CompletedHybridCodes` -/

/-- Tagged triple `λ f g h. h t` placing non-computable atoms in a disjoint
branch of `INL (INL (INL _))` without colliding with `QBOT` (`K`) or `QTOP` (`F`). -/
def tri3 (t : Behavior) : Behavior :=
  lam3 (v0 ⋆ cst t)

theorem tri3_apply (t f g h : Behavior) :
    ap (ap (ap (tri3 t) f) g) h = ap h t := by
  unfold tri3; beta

/-- Peano natural encoding `0 ↦ K`, `n + 1 ↦ inr (natCode n)`. -/
def natCode : Nat → Behavior
  | 0 => Algebra.denote .k
  | n + 1 => Behavior.inr (natCode n)

local macro "beta_step" : tactic =>
  `(tactic| simp only [lam1_apply, lam2_apply, lam3_apply, lam4_apply,
    Algebra.eval, eval_cst, Fin.cases_zero, Fin.cases_succ])

/-- Exact-match combinator for `natCode`. -/
def matchNat : Nat → Behavior
  | 0 => lam1 (v0 ⋆ cst (Algebra.denote .identity) ⋆ cst (ap (Algebra.denote .k) ⊥))
  | n + 1 => lam1 (v0 ⋆ cst ⊥ ⋆ cst (matchNat n))

theorem matchNat_self (n : Nat) :
    ap (matchNat n) (natCode n) = Algebra.denote .identity := by
  induction n with
  | zero =>
    unfold matchNat natCode; beta_step
    exact Behavior.k_apply _ _
  | succ n ih =>
    unfold matchNat natCode; beta_step
    change ap (ap (Behavior.inr (natCode n)) ⊥) (matchNat n) = _
    rw [Behavior.inr_apply]
    exact ih

theorem matchNat_ne {n m : Nat} (h : m ≠ n) :
    ap (matchNat n) (natCode m) = ⊥ := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact absurd rfl h
    | succ m =>
      unfold matchNat natCode; beta_step
      change ap (ap (Behavior.inr (natCode m)) (Algebra.denote .identity))
        (ap (Algebra.denote .k) ⊥) = ⊥
      rw [Behavior.inr_apply, Behavior.k_apply]
  | succ n ih =>
    cases m with
    | zero =>
      unfold matchNat natCode; beta_step
      exact Behavior.k_apply _ _
    | succ m =>
      unfold matchNat natCode; beta_step
      change ap (ap (Behavior.inr (natCode m)) ⊥) (matchNat n) = ⊥
      rw [Behavior.inr_apply]
      exact ih (fun hm => h (congrArg Nat.succ hm))

/-- Flat syntax codes extending `CompletedHybridCodes` (`CODE`) with a disjoint atom branch. -/
inductive LeanCode : Type where
  | qbot
  | qtop
  | qjoin (l r : LeanCode)
  | qapp (l r : LeanCode)
  | lit (x : LeanLit)
  | atom (n : Nat)
  deriving DecidableEq

/-- Concrete `Behavior` code for each `LeanCode`, coinciding with `Val.code` on `CodeTerm codeShape`. -/
def LeanCode.code : LeanCode → Behavior
  | .qbot => QBOT
  | .qtop => QTOP
  | .qjoin l r => ap (ap QJOIN l.code) r.code
  | .qapp l r => ap (ap QAPP l.code) r.code
  | .lit x => Behavior.inr x.behavior
  | .atom n => Behavior.inl (Behavior.inl (Behavior.inl (tri3 (natCode n))))

/-- Structural size measure on `Val codeShape s` for well-founded recursion. -/
def valSize : {s : HuffmanCode.CodeShape} → HuffmanCode.Val codeShape s → Nat
  | _, .unit _ => 1
  | _, .bin _ l r => valSize l + valSize r + 1
  | _, .boolT _ _ => 1
  | _, .boolF _ _ => 1
  | _, .none _ _ => 1
  | _, .some _ x => valSize x + 1
  | _, .inl x => valSize x + 1
  | _, .inr x => valSize x + 1
  | _, .literal _ _ => 1

/-- Embed any canonical `CodeTerm codeShape` into `LeanCode` with zero conversion on `.code`. -/
def LeanCode.ofCodeTerm : HuffmanCode.CodeTerm codeShape → LeanCode
  | .inl (.inl (.inl (.boolT _ _))) => .qbot
  | .inl (.inl (.inl (.boolF _ _))) => .qtop
  | .inl (.inl (.inr (.bin _ l r))) => .qjoin (ofCodeTerm l) (ofCodeTerm r)
  | .inl (.inr (.bin _ l r)) => .qapp (ofCodeTerm l) (ofCodeTerm r)
  | .inr (.literal _ i) => .lit (LeanLit.ofIkf i)
termination_by t => valSize t
decreasing_by all_goals simp only [valSize]; omega

theorem LeanCode.ofCodeTerm_code (t : HuffmanCode.CodeTerm codeShape) :
    (LeanCode.ofCodeTerm t).code = t.code := by
  fun_induction LeanCode.ofCodeTerm t with
  | case1 => rfl
  | case2 => rfl
  | case3 l r ihl ihr =>
    simp only [LeanCode.code, qjoin_pure, ihl, ihr]
    rfl
  | case4 l r ihl ihr =>
    simp only [LeanCode.code, qapp_pure, ihl, ihr]
    rfl
  | case5 i =>
    simp only [LeanCode.code, ← ikf_encode_eq i]
    rfl

/-! ## Exact-match combinators for `LeanCode` -/

def matchInl (h : Behavior) : Behavior :=
  lam1 (v0 ⋆ cst h ⋆ cst (ap (Algebra.denote .k) ⊥))

def matchInr (h : Behavior) : Behavior :=
  lam1 (v0 ⋆ cst (ap (Algebra.denote .k) ⊥) ⋆ cst h)

def matchPair (ml mr : Behavior) : Behavior :=
  lam1 (v0 ⋆ cst (lam2 (cst ml ⋆ v1 ⋆ (cst mr ⋆ v0))))

def matchQBotInner : Behavior :=
  lam1 (v0 ⋆ cst (ap (Algebra.denote .k) (Algebra.denote .identity)) ⋆
    cst (ap (Algebra.denote .k) ⊥) ⋆ cst (ap (Algebra.denote .k) ⊥))

def matchQTopInner : Behavior :=
  lam1 (v0 ⋆ cst (ap (Algebra.denote .k) ⊥) ⋆
    cst (ap (Algebra.denote .k) (Algebra.denote .identity)) ⋆ cst (ap (Algebra.denote .k) ⊥))

def matchAtomInner (mn : Behavior) : Behavior :=
  lam1 (v0 ⋆ cst (ap (Algebra.denote .k) ⊥) ⋆ cst (ap (Algebra.denote .k) ⊥) ⋆ cst mn)

private theorem matchInl_inl (h x : Behavior) : ap (matchInl h) (Behavior.inl x) = ap h x := by
  unfold matchInl; beta_step
  change ap (ap (Behavior.inl x) h) (ap (Algebra.denote .k) ⊥) = ap h x
  rw [Behavior.inl_apply]

private theorem matchInl_inr (h x : Behavior) : ap (matchInl h) (Behavior.inr x) = ⊥ := by
  unfold matchInl; beta_step
  change ap (ap (Behavior.inr x) h) (ap (Algebra.denote .k) ⊥) = ⊥
  rw [Behavior.inr_apply, Behavior.k_apply]

private theorem matchInr_inl (h x : Behavior) : ap (matchInr h) (Behavior.inl x) = ⊥ := by
  unfold matchInr; beta_step
  change ap (ap (Behavior.inl x) (ap (Algebra.denote .k) ⊥)) h = ⊥
  rw [Behavior.inl_apply, Behavior.k_apply]

private theorem matchInr_inr (h x : Behavior) : ap (matchInr h) (Behavior.inr x) = ap h x := by
  unfold matchInr; beta_step
  change ap (ap (Behavior.inr x) (ap (Algebra.denote .k) ⊥)) h = ap h x
  rw [Behavior.inr_apply]

private theorem matchPair_pair (ml mr a b : Behavior) :
    ap (matchPair ml mr) (Algebra.pair a b) = ap (ap ml a) (ap mr b) := by
  unfold matchPair; beta_step
  change ap (Algebra.pair a b) (lam2 (cst ml ⋆ v1 ⋆ (cst mr ⋆ v0))) = _
  rw [Behavior.pair_apply]; beta_step
  rfl

private theorem matchQBotInner_k :
    ap matchQBotInner (Algebra.denote .k) = Algebra.denote .identity := by
  unfold matchQBotInner; beta_step
  change ap (ap (ap (Algebra.denote .k) (ap (Algebra.denote .k) (Algebra.denote .identity)))
    (ap (Algebra.denote .k) ⊥)) (ap (Algebra.denote .k) ⊥) = _
  rw [Behavior.k_apply, Behavior.k_apply]

private theorem matchQBotInner_f :
    ap matchQBotInner Behavior.falseSelector = ⊥ := by
  unfold matchQBotInner; beta_step
  change ap (ap (ap Behavior.falseSelector (ap (Algebra.denote .k) (Algebra.denote .identity)))
    (ap (Algebra.denote .k) ⊥)) (ap (Algebra.denote .k) ⊥) = ⊥
  rw [Behavior.falseSelector_apply, Behavior.k_apply]

private theorem matchQBotInner_tri3 (t : Behavior) :
    ap matchQBotInner (tri3 t) = ⊥ := by
  unfold matchQBotInner; beta_step
  change ap (ap (ap (tri3 t) (ap (Algebra.denote .k) (Algebra.denote .identity)))
    (ap (Algebra.denote .k) ⊥)) (ap (Algebra.denote .k) ⊥) = ⊥
  rw [tri3_apply, Behavior.k_apply]

private theorem matchQTopInner_k :
    ap matchQTopInner (Algebra.denote .k) = ⊥ := by
  unfold matchQTopInner; beta_step
  change ap (ap (ap (Algebra.denote .k) (ap (Algebra.denote .k) ⊥))
    (ap (Algebra.denote .k) (Algebra.denote .identity))) (ap (Algebra.denote .k) ⊥) = ⊥
  rw [Behavior.k_apply, Behavior.k_apply]

private theorem matchQTopInner_f :
    ap matchQTopInner Behavior.falseSelector = Algebra.denote .identity := by
  unfold matchQTopInner; beta_step
  change ap (ap (ap Behavior.falseSelector (ap (Algebra.denote .k) ⊥))
    (ap (Algebra.denote .k) (Algebra.denote .identity))) (ap (Algebra.denote .k) ⊥) = _
  rw [Behavior.falseSelector_apply, Behavior.k_apply]

private theorem matchQTopInner_tri3 (t : Behavior) :
    ap matchQTopInner (tri3 t) = ⊥ := by
  unfold matchQTopInner; beta_step
  change ap (ap (ap (tri3 t) (ap (Algebra.denote .k) ⊥))
    (ap (Algebra.denote .k) (Algebra.denote .identity))) (ap (Algebra.denote .k) ⊥) = ⊥
  rw [tri3_apply, Behavior.k_apply]

private theorem matchAtomInner_k (mn : Behavior) :
    ap (matchAtomInner mn) (Algebra.denote .k) = ⊥ := by
  unfold matchAtomInner; beta_step
  change ap (ap (ap (Algebra.denote .k) (ap (Algebra.denote .k) ⊥))
    (ap (Algebra.denote .k) ⊥)) mn = ⊥
  rw [Behavior.k_apply, Behavior.k_apply]

private theorem matchAtomInner_f (mn : Behavior) :
    ap (matchAtomInner mn) Behavior.falseSelector = ⊥ := by
  unfold matchAtomInner; beta_step
  change ap (ap (ap Behavior.falseSelector (ap (Algebra.denote .k) ⊥))
    (ap (Algebra.denote .k) ⊥)) mn = ⊥
  rw [Behavior.falseSelector_apply, Behavior.k_apply]

private theorem matchAtomInner_tri3 (mn t : Behavior) :
    ap (matchAtomInner mn) (tri3 t) = ap mn t := by
  unfold matchAtomInner; beta_step
  change ap (ap (ap (tri3 t) (ap (Algebra.denote .k) ⊥)) (ap (Algebra.denote .k) ⊥)) mn = ap mn t
  rw [tri3_apply]

/-- Pure SKJ exact-match combinator for every `LeanCode`. -/
def matchLeanCode : LeanCode → Behavior
  | .qbot => matchInl (matchInl (matchInl matchQBotInner))
  | .qtop => matchInl (matchInl (matchInl matchQTopInner))
  | .qjoin l r => matchInl (matchInl (matchInr (matchPair (matchLeanCode l) (matchLeanCode r))))
  | .qapp l r => matchInl (matchInr (matchPair (matchLeanCode l) (matchLeanCode r)))
  | .lit x => matchInr (matchLit x)
  | .atom n => matchInl (matchInl (matchInl (matchAtomInner (matchNat n))))

theorem matchLeanCode_self (c : LeanCode) :
    ap (matchLeanCode c) c.code = Algebra.denote .identity := by
  induction c with
  | qbot =>
    simp only [matchLeanCode, LeanCode.code, QBOT, matchInl_inl, matchQBotInner_k]
  | qtop =>
    simp only [matchLeanCode, LeanCode.code, QTOP, matchInl_inl, matchQTopInner_f]
  | qjoin l r ihl ihr =>
    simp only [matchLeanCode, LeanCode.code, qjoin_pure, matchInl_inl, matchInr_inr,
      matchPair_pair, ihl, ihr, Behavior.identity_apply]
  | qapp l r ihl ihr =>
    simp only [matchLeanCode, LeanCode.code, qapp_pure, matchInl_inl, matchInr_inr,
      matchPair_pair, ihl, ihr, Behavior.identity_apply]
  | lit x =>
    simp only [matchLeanCode, LeanCode.code, matchInr_inr, matchLit_self]
  | atom n =>
    simp only [matchLeanCode, LeanCode.code, matchInl_inl, matchAtomInner_tri3, matchNat_self]

theorem matchLeanCode_ne {c d : LeanCode} (h : d ≠ c) :
    ap (matchLeanCode c) d.code = ⊥ := by
  induction c generalizing d with
  | qbot =>
    cases d with
    | qbot => exact absurd rfl h
    | qtop => simp only [matchLeanCode, LeanCode.code, QTOP, matchInl_inl, matchQBotInner_f]
    | qjoin _ _ => simp only [matchLeanCode, LeanCode.code, qjoin_pure, matchInl_inl, matchInl_inr]
    | qapp _ _ => simp only [matchLeanCode, LeanCode.code, qapp_pure, matchInl_inl, matchInl_inr]
    | lit _ => simp only [matchLeanCode, LeanCode.code, matchInl_inr]
    | atom _ => simp only [matchLeanCode, LeanCode.code, matchInl_inl, matchQBotInner_tri3]
  | qtop =>
    cases d with
    | qbot => simp only [matchLeanCode, LeanCode.code, QBOT, matchInl_inl, matchQTopInner_k]
    | qtop => exact absurd rfl h
    | qjoin _ _ => simp only [matchLeanCode, LeanCode.code, qjoin_pure, matchInl_inl, matchInl_inr]
    | qapp _ _ => simp only [matchLeanCode, LeanCode.code, qapp_pure, matchInl_inl, matchInl_inr]
    | lit _ => simp only [matchLeanCode, LeanCode.code, matchInl_inr]
    | atom _ => simp only [matchLeanCode, LeanCode.code, matchInl_inl, matchQTopInner_tri3]
  | qjoin l r ihl ihr =>
    cases d with
    | qbot => simp only [matchLeanCode, LeanCode.code, QBOT, matchInl_inl, matchInr_inl]
    | qtop => simp only [matchLeanCode, LeanCode.code, QTOP, matchInl_inl, matchInr_inl]
    | qjoin dl dr =>
      simp only [matchLeanCode, LeanCode.code, qjoin_pure, matchInl_inl, matchInr_inr,
        matchPair_pair]
      by_cases hl : dl = l
      · have hr : dr ≠ r := fun hr => h (by rw [hl, hr])
        rw [hl, matchLeanCode_self, ihr hr, Behavior.identity_apply]
      · rw [ihl hl, Behavior.bot_apply]
    | qapp _ _ => simp only [matchLeanCode, LeanCode.code, qapp_pure, matchInl_inl, matchInl_inr]
    | lit _ => simp only [matchLeanCode, LeanCode.code, matchInl_inr]
    | atom _ => simp only [matchLeanCode, LeanCode.code, matchInl_inl, matchInr_inl]
  | qapp l r ihl ihr =>
    cases d with
    | qbot => simp only [matchLeanCode, LeanCode.code, QBOT, matchInl_inl, matchInr_inl]
    | qtop => simp only [matchLeanCode, LeanCode.code, QTOP, matchInl_inl, matchInr_inl]
    | qjoin _ _ => simp only [matchLeanCode, LeanCode.code, qjoin_pure, matchInl_inl, matchInr_inl]
    | qapp dl dr =>
      simp only [matchLeanCode, LeanCode.code, qapp_pure, matchInl_inl, matchInr_inr,
        matchPair_pair]
      by_cases hl : dl = l
      · have hr : dr ≠ r := fun hr => h (by rw [hl, hr])
        rw [hl, matchLeanCode_self, ihr hr, Behavior.identity_apply]
      · rw [ihl hl, Behavior.bot_apply]
    | lit _ => simp only [matchLeanCode, LeanCode.code, matchInl_inr]
    | atom _ => simp only [matchLeanCode, LeanCode.code, matchInl_inl, matchInr_inl]
  | lit x =>
    cases d with
    | qbot => simp only [matchLeanCode, LeanCode.code, QBOT, matchInr_inl]
    | qtop => simp only [matchLeanCode, LeanCode.code, QTOP, matchInr_inl]
    | qjoin _ _ => simp only [matchLeanCode, LeanCode.code, qjoin_pure, matchInr_inl]
    | qapp _ _ => simp only [matchLeanCode, LeanCode.code, qapp_pure, matchInr_inl]
    | lit y =>
      have hne : y ≠ x := fun hy => h (congrArg LeanCode.lit hy)
      simp only [matchLeanCode, LeanCode.code, matchInr_inr, matchLit_ne hne]
    | atom _ => simp only [matchLeanCode, LeanCode.code, matchInr_inl]
  | atom n =>
    cases d with
    | qbot => simp only [matchLeanCode, LeanCode.code, QBOT, matchInl_inl, matchAtomInner_k]
    | qtop => simp only [matchLeanCode, LeanCode.code, QTOP, matchInl_inl, matchAtomInner_f]
    | qjoin _ _ => simp only [matchLeanCode, LeanCode.code, qjoin_pure, matchInl_inl, matchInl_inr]
    | qapp _ _ => simp only [matchLeanCode, LeanCode.code, qapp_pure, matchInl_inl, matchInl_inr]
    | lit _ => simp only [matchLeanCode, LeanCode.code, matchInl_inr]
    | atom m =>
      have hne : m ≠ n := fun hm => h (congrArg LeanCode.atom hm)
      simp only [matchLeanCode, LeanCode.code, matchInl_inl, matchAtomInner_tri3, matchNat_ne hne]

/-! ## Semiset packing, guarded dispatch, and `evalClass` -/

/-- Semiset packing of a set of `LeanCode`s: `⨆ c ∈ E, BOX c.code`. -/
def pack (E : Set LeanCode) : Completion :=
  ⨆ c ∈ E, app BOX (embed c.code)

theorem pack_apply (E : Set LeanCode) (f : Completion) :
    app (pack E) f = ⨆ c ∈ E, app f (embed c.code) := by
  rw [pack, app_iSup_left]
  refine iSup_congr fun c => ?_
  rw [app_iSup_left]
  refine iSup_congr fun _ => ?_
  exact box_apply _ _

theorem box_le_pack_iff (E : Set LeanCode) (c : LeanCode) :
    app BOX (embed c.code) ≤ pack E ↔ c ∈ E := by
  constructor
  · intro h
    by_contra hc
    have hm := Completion.app_mono h (le_refl (embed (matchLeanCode c)))
    rw [box_apply, Completion.app_embed, matchLeanCode_self, pack_apply] at hm
    have hbot : (⨆ d ∈ E, app (embed (matchLeanCode c)) (embed d.code)) ≤ ⊥ := by
      refine iSup₂_le fun d hd => ?_
      have hne : d ≠ c := fun heq => hc (heq ▸ hd)
      rw [Completion.app_embed, matchLeanCode_ne hne, embed_bot_eq]
    exact identity_ne_bot (le_bot_iff.mp (hm.trans hbot))
  · intro hc
    exact le_biSup (fun d : LeanCode => app BOX (embed d.code)) hc

theorem pack_le_iff (E₁ E₂ : Set LeanCode) : pack E₁ ≤ pack E₂ ↔ E₁ ⊆ E₂ := by
  constructor
  · intro h c hc
    exact (box_le_pack_iff E₂ c).mp (((box_le_pack_iff E₁ c).mpr hc).trans h)
  · intro h
    exact iSup₂_le fun c hc => (box_le_pack_iff E₂ c).mpr (h hc)

/-- Guarded dispatch element `λ s. s (matchLeanCode c) v` in `Completion`. -/
def guard (c : LeanCode) (v : Completion) : Completion :=
  app (app C (app (app C I) (embed (matchLeanCode c)))) v

theorem guard_apply (c : LeanCode) (v s : Completion) :
    app (guard c v) s = app (app s (embed (matchLeanCode c))) v := by
  rw [guard, Completion.tran_apply, Completion.tran_apply, Completion.identity_apply]

theorem guard_box_self (c : LeanCode) (v : Completion) :
    app (guard c v) (app BOX (embed c.code)) = v := by
  rw [guard_apply, box_apply, Completion.app_embed, matchLeanCode_self, Completion.identity_apply]

theorem guard_box_ne {c d : LeanCode} (h : d ≠ c) (v : Completion) :
    app (guard c v) (app BOX (embed d.code)) = ⊥ := by
  rw [guard_apply, box_apply, Completion.app_embed, matchLeanCode_ne h, Completion.bot_apply,
    embed_bot_eq]

theorem guard_iSup (c : LeanCode) (v : Completion) {ι : Sort*} (X : ι → Completion) :
    app (guard c v) (⨆ i, X i) = ⨆ i, app (guard c v) (X i) := by
  rw [guard_apply, app_iSup_left, app_iSup_left]
  exact iSup_congr fun i => (guard_apply c v (X i)).symm

/-- Completed dispatch over `LeanCode` semisets: `⨆ c, guard c (G c)`. -/
def evalClass (G : LeanCode → Completion) : Completion :=
  ⨆ c : LeanCode, guard c (G c)

theorem evalClass_iSup (G : LeanCode → Completion) {ι : Sort*} (X : ι → Completion) :
    app (evalClass G) (⨆ i, X i) = ⨆ i, app (evalClass G) (X i) := by
  rw [evalClass, app_iSup_left]
  simp_rw [guard_iSup]
  rw [iSup_comm]
  exact iSup_congr fun i => (app_iSup_left _ _).symm

theorem additive_evalClass (G : LeanCode → Completion) : Completed.additive (evalClass G) := by
  intro x y
  have hsup : x ⊔ y = ⨆ b : Bool, cond b x y := by
    rw [iSup_bool_eq]; rfl
  rw [hsup, evalClass_iSup, iSup_bool_eq]; rfl

theorem evalClass_bot (G : LeanCode → Completion) : app (evalClass G) BOT = BOT := by
  rw [embed_bot_eq]
  have h := evalClass_iSup G (fun i : Empty => Empty.elim i)
  simpa only [iSup_of_empty] using h

theorem evalClass_top (G : LeanCode → Completion) : app (evalClass G) TOP = TOP := by
  refine le_antisymm (Completion.le_embed_top _) ?_
  have hq : app (guard .qbot (G .qbot)) TOP = TOP := by
    rw [guard_apply, Completion.top_apply, Completion.top_apply]
  calc TOP = app (guard .qbot (G .qbot)) TOP := hq.symm
    _ ≤ app (evalClass G) TOP :=
      Completion.app_mono (le_iSup (fun c => guard c (G c)) .qbot) le_rfl

theorem evalClass_box (G : LeanCode → Completion) (c : LeanCode) :
    app (evalClass G) (app BOX (embed c.code)) = G c := by
  refine le_antisymm ?_ ?_
  · rw [evalClass, app_iSup_left]
    refine iSup_le fun d => ?_
    by_cases h : c = d
    · subst h; rw [guard_box_self]
    · rw [guard_box_ne h]; exact _root_.bot_le
  · calc G c = app (guard c (G c)) (app BOX (embed c.code)) := (guard_box_self c (G c)).symm
      _ ≤ app (evalClass G) (app BOX (embed c.code)) :=
        Completion.app_mono (le_iSup (fun d => guard d (G d)) c) le_rfl

theorem evalClass_pack (G : LeanCode → Completion) (E : Set LeanCode) :
    app (evalClass G) (pack E) = ⨆ c ∈ E, G c := by
  simp only [pack, evalClass_iSup, evalClass_box]

/-! ## Semantic evaluator, equivalence relation, and propositional preorder -/

/-- Behavior denotation of a `LeanCode`. -/
def leanBehavior : LeanCode → Behavior
  | .qbot => ⊥
  | .qtop => Top.top
  | .qjoin l r => leanBehavior l ⊔ leanBehavior r
  | .qapp l r => ap (leanBehavior l) (leanBehavior r)
  | .lit x => x.behavior
  | .atom 0 => Algebra.denote .k
  | .atom 1 => Algebra.denote .identity
  | .atom 2 => Algebra.denote .identity
  | .atom 3 => Algebra.denote .identity
  | .atom _ => ⊥

/-- Completed semantic denotation of a `LeanCode`. -/
def leanSem (c : LeanCode) : Completion :=
  embed (leanBehavior c)

theorem leanSem_qbot : leanSem .qbot = BOT := rfl
theorem leanSem_qtop : leanSem .qtop = TOP := rfl

theorem leanSem_qjoin (l r : LeanCode) :
    leanSem (.qjoin l r) = leanSem l ⊔ leanSem r :=
  Completion.embed_sup _ _

theorem leanSem_qapp (l r : LeanCode) :
    leanSem (.qapp l r) = app (leanSem l) (leanSem r) := by
  rw [leanSem, leanSem, leanSem, Completion.app_embed]; rfl

theorem leanSem_lit (x : LeanLit) : leanSem (.lit x) = embed x.behavior := rfl

theorem leanSem_ofCodeTerm (t : HuffmanCode.CodeTerm codeShape) :
    leanSem (LeanCode.ofCodeTerm t) = embed t.denote := by
  fun_induction LeanCode.ofCodeTerm t with
  | case1 => rfl
  | case2 => rfl
  | case3 l r ihl ihr =>
    rw [leanSem_qjoin, ihl, ihr, ← Completion.embed_sup]
    rfl
  | case4 l r ihl ihr =>
    rw [leanSem_qapp, ihl, ihr, Completion.app_embed]
    congr 1
    change ap l.denote r.denote = ap (ap (Algebra.denote .identity) l.denote) r.denote
    rw [Behavior.identity_apply]
  | case5 i =>
    rw [leanSem_lit, ← ikf_encode_eq i]
    rfl

/-- Semantic equivalence relation on `LeanCode`. -/
def leanRel (a b : LeanCode) : Prop :=
  leanSem a = leanSem b

theorem leanRel_equiv : Equivalence leanRel where
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

theorem leanRel_congr_qapp {f₁ f₂ x₁ x₂ : LeanCode}
    (hf : leanRel f₁ f₂) (hx : leanRel x₁ x₂) :
    leanRel (.qapp f₁ x₁) (.qapp f₂ x₂) := by
  unfold leanRel at hf hx ⊢
  rw [leanSem_qapp, leanSem_qapp, hf, hx]

/-- Propositional preorder via boolean probing at `(I, BOT)`. -/
def leanLe (a b : LeanCode) : Prop :=
  app (app (leanSem a) I) BOT ≤ app (app (leanSem b) I) BOT

theorem leanLe_refl (a : LeanCode) : leanLe a a := le_rfl

theorem leanLe_trans {a b c : LeanCode} (hab : leanLe a b) (hbc : leanLe b c) : leanLe a c :=
  hab.trans hbc

/-- Equivalence class of a `LeanCode` packed as a semiset. -/
def classOf (c : LeanCode) : Completion :=
  pack { d | leanRel c d }

/-- Downward-closed propositional class of a `LeanCode` packed as a semiset. -/
def propClassOf (c : LeanCode) : Completion :=
  pack { d | leanLe d c }

theorem box_le_classOf_iff (a b : LeanCode) :
    app BOX (embed b.code) ≤ classOf a ↔ leanRel a b :=
  box_le_pack_iff { d | leanRel a d } b

theorem classOf_eq_iff (a b : LeanCode) :
    classOf a = classOf b ↔ leanRel a b := by
  constructor
  · intro h
    have hb : app BOX (embed b.code) ≤ classOf a :=
      h ▸ (box_le_classOf_iff b b).mpr (leanRel_equiv.refl b)
    exact (box_le_classOf_iff a b).mp hb
  · intro hab
    refine le_antisymm ?_ ?_
    · exact (pack_le_iff _ _).mpr fun d hd => leanRel_equiv.trans (leanRel_equiv.symm hab) hd
    · exact (pack_le_iff _ _).mpr fun d hd => leanRel_equiv.trans hab hd

theorem propClassOf_le_iff (a b : LeanCode) :
    propClassOf a ≤ propClassOf b ↔ leanLe a b := by
  rw [propClassOf, propClassOf, pack_le_iff]
  constructor
  · intro h; exact h (leanLe_refl a)
  · intro hab d hda; exact leanLe_trans hda hab

theorem evalClass_classOf {G : LeanCode → Completion}
    (hG : ∀ a b, leanRel a b → G a = G b) (c : LeanCode) :
    app (evalClass G) (classOf c) = G c := by
  rw [classOf, evalClass_pack]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun d hd => ?_
    exact (hG c d hd).ge
  · exact le_iSup₂_of_le c (leanRel_equiv.refl c) le_rfl

/-! ## Exported completed constants and predicates -/

/-- Equivalence-class closure operator on `LeanCode` semisets: `I ⊔ evalClass classOf`. -/
def LEANCLOSE : Completion :=
  I ⊔ evalClass classOf

/-- Quoting map from canonical codes into `LeanCode` equivalence classes: `COMP LEANCLOSE BOX`. -/
def LEANQUOTE : Completion :=
  comp LEANCLOSE BOX

/-- Comonadic application on `LeanCode` classes: `COMP (B LEANCLOSE) SAPP`. -/
def LAPP : Completion :=
  comp (app B LEANCLOSE) (embed SAPP)

/-- Semantic evaluator on `LeanCode` classes. -/
def LEVAL : Completion :=
  evalClass leanSem

/-- Propositional quotient map on `LeanCode` classes. -/
def LPROP : Completion :=
  evalClass propClassOf

/-- Totality test on `LeanCode` classes. -/
def LTEST : Completion :=
  evalClass fun _ => I

def LI : Completion := app LEANQUOTE (app INR I)
def LK : Completion := app LEANQUOTE (app INR K)
def LS : Completion := app LEANQUOTE (app INR S)
def LB : Completion := app LEANQUOTE (app INR B)
def LC : Completion := app LEANQUOTE (app INR C)
def LTRUE : Completion := LK
def LFALSE : Completion := app LEANQUOTE (app INR F)
def LQUOT : Completion := classOf (.atom 0)
def LQMAKE : Completion := classOf (.atom 1)
def LQLIFT : Completion := classOf (.atom 2)
def LCHOICE : Completion := classOf (.atom 3)

/-- Membership in the semantic equivalence-class quotient over `LeanCode`. -/
def IsClass (x : Completion) : Prop :=
  ∃ c : LeanCode, x = classOf c

/-- Computable/total class predicate. -/
def IsComp (x : Completion) : Prop :=
  ∃ c : LeanCode, x = classOf c

/-- Completed semiset join of boxed `LeanCode`s. -/
def IsCodeJoin (x : Completion) : Prop :=
  ∃ E : Set LeanCode, x = pack E

/-! ## Core `LEANCLOSE`, `LEANQUOTE`, and `LAPP` identities -/

theorem leanquote_def : LEANQUOTE = comp LEANCLOSE BOX := rfl

theorem lapp_def : LAPP = comp (app B LEANCLOSE) (embed SAPP) := rfl

theorem id_le_leanclose : I ≤ LEANCLOSE := le_sup_left

theorem leanclose_iSup {ι : Sort*} (X : ι → Completion) :
    app LEANCLOSE (⨆ i, X i) = ⨆ i, app LEANCLOSE (X i) := by
  rw [LEANCLOSE, Completion.sup_app, Completion.identity_apply, evalClass_iSup]
  simp only [Completion.sup_app, Completion.identity_apply, iSup_sup_eq]

theorem leanclose_sup (s t : Completion) :
    app LEANCLOSE (s ⊔ t) = app LEANCLOSE s ⊔ app LEANCLOSE t := by
  rw [LEANCLOSE, Completion.sup_app, Completion.sup_app, Completion.sup_app,
    Completion.identity_apply, Completion.identity_apply, Completion.identity_apply,
    additive_evalClass classOf s t, sup_sup_sup_comm]

theorem additive_LEANCLOSE : Completed.additive LEANCLOSE := leanclose_sup

theorem leanclose_bot : app LEANCLOSE BOT = BOT := by
  rw [LEANCLOSE, Completion.sup_app, Completion.identity_apply, evalClass_bot, sup_idem]

theorem leanclose_top : app LEANCLOSE TOP = TOP := by
  rw [LEANCLOSE, Completion.sup_app, Completion.identity_apply, evalClass_top, sup_idem]

theorem leanclose_box (c : LeanCode) :
    app LEANCLOSE (app BOX (embed c.code)) = classOf c := by
  rw [LEANCLOSE, Completion.sup_app, Completion.identity_apply, evalClass_box]
  exact sup_eq_right.mpr ((box_le_classOf_iff c c).mpr (leanRel_equiv.refl c))

theorem leanclose_pack (E : Set LeanCode) :
    app LEANCLOSE (pack E) = ⨆ c ∈ E, classOf c := by
  simp only [pack, leanclose_iSup, leanclose_box]

theorem leanclose_classOf (c : LeanCode) :
    app LEANCLOSE (classOf c) = classOf c := by
  rw [classOf, leanclose_pack]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun d hd => ?_
    exact ((classOf_eq_iff c d).mpr hd).ge
  · exact le_iSup₂_of_le c (leanRel_equiv.refl c) le_rfl

theorem leanclose_idempotent {x : Completion} (hx : IsClass x) :
    app LEANCLOSE x = x := by
  obtain ⟨c, rfl⟩ := hx
  exact leanclose_classOf c

theorem leanquote_code (c : LeanCode) :
    app LEANQUOTE (embed c.code) = classOf c := by
  rw [LEANQUOTE, Completion.comp_apply, leanclose_box]

theorem li_def : LI = app LEANQUOTE (app INR I) := rfl
theorem lk_def : LK = app LEANQUOTE (app INR K) := rfl
theorem ls_def : LS = app LEANQUOTE (app INR S) := rfl
theorem lb_def : LB = app LEANQUOTE (app INR B) := rfl
theorem lc_def : LC = app LEANQUOTE (app INR C) := rfl
theorem ltrue_eq_lk : LTRUE = LK := rfl
theorem lfalse_def : LFALSE = app LEANQUOTE (app INR F) := rfl

theorem li_eq_classOf : LI = classOf (.lit .i) := by
  rw [li_def, Completion.app_embed]; exact leanquote_code (.lit .i)

theorem lk_eq_classOf : LK = classOf (.lit .k) := by
  rw [lk_def, Completion.app_embed]; exact leanquote_code (.lit .k)

theorem ls_eq_classOf : LS = classOf (.lit .s) := by
  rw [ls_def, Completion.app_embed]; exact leanquote_code (.lit .s)

theorem lb_eq_classOf : LB = classOf (.lit .b) := by
  rw [lb_def, Completion.app_embed]; exact leanquote_code (.lit .b)

theorem lc_eq_classOf : LC = classOf (.lit .c) := by
  rw [lc_def, Completion.app_embed]; exact leanquote_code (.lit .c)

theorem ltrue_eq_classOf : LTRUE = classOf (.lit .k) := lk_eq_classOf

theorem lfalse_eq_classOf : LFALSE = classOf (.lit .f) := by
  rw [lfalse_def, Completion.app_embed]; exact leanquote_code (.lit .f)

theorem lapp_apply (s t : Completion) :
    app (app LAPP s) t = app LEANCLOSE (app (app (embed SAPP) s) t) := by
  rw [lapp_def, Completion.comp_apply, b_apply]

theorem sapp_le_lapp : embed SAPP ≤ LAPP := by
  apply Completion.le_of_app_le; intro s
  apply Completion.le_of_app_le; intro t
  rw [lapp_apply]
  calc app (app (embed SAPP) s) t = app I (app (app (embed SAPP) s) t) :=
        (Completion.identity_apply _).symm
    _ ≤ app LEANCLOSE (app (app (embed SAPP) s) t) :=
        Completion.app_mono id_le_leanclose le_rfl

theorem lapp_bot : app LAPP BOT = BOT := by
  apply Completion.ext_app; intro t
  rw [lapp_apply, sapp_bot, Completion.bot_apply, leanclose_bot]

theorem lapp_top : app LAPP TOP = TOP := by
  apply Completion.ext_app; intro t
  rw [lapp_apply, sapp_top, Completion.top_apply, leanclose_top]

theorem additive_LAPP : Completed.additive LAPP := by
  intro s1 s2
  apply Completion.ext_app; intro t
  rw [lapp_apply, sapp_sup_left, Completion.sup_app, leanclose_sup, Completion.sup_app,
    lapp_apply, lapp_apply]

theorem sapp_pack (E₁ E₂ : Set LeanCode) :
    app (app (embed SAPP) (pack E₁)) (pack E₂) =
      ⨆ a ∈ E₁, ⨆ b ∈ E₂, app BOX (embed (LeanCode.qapp a b).code) := by
  apply Completion.ext_app; intro f
  rw [sapp_apply, pack_apply]
  conv_rhs => rw [app_iSup_left]
  refine iSup_congr fun a => ?_
  conv_rhs => rw [app_iSup_left]
  refine iSup_congr fun _ => ?_
  rw [Completion.comp_apply, Completion.comp_apply, pack_apply]
  conv_rhs => rw [app_iSup_left]
  refine iSup_congr fun b => ?_
  conv_rhs => rw [app_iSup_left]
  refine iSup_congr fun _ => ?_
  rw [b_apply, box_apply, Completion.app_embed, Completion.app_embed]
  rfl

theorem lapp_pack (E₁ E₂ : Set LeanCode) :
    app (app LAPP (pack E₁)) (pack E₂) = ⨆ a ∈ E₁, ⨆ b ∈ E₂, classOf (.qapp a b) := by
  rw [lapp_apply, sapp_pack]
  simp only [leanclose_iSup, leanclose_box]

theorem lapp_classOf (a b : LeanCode) :
    app (app LAPP (classOf a)) (classOf b) = classOf (.qapp a b) := by
  rw [classOf, classOf, lapp_pack]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a' ha' => iSup₂_le fun b' hb' => ?_
    exact ((classOf_eq_iff (.qapp a b) (.qapp a' b')).mpr (leanRel_congr_qapp ha' hb')).ge
  · exact le_iSup₂_of_le a (leanRel_equiv.refl a)
      (le_iSup₂_of_le b (leanRel_equiv.refl b) le_rfl)

/-! ## Bridge theorems with `CompletedHybridCodes` (`IsCode`, `QAPP`, `EVAL`) -/

theorem isClass_leanquote {c : Completion} (hc : IsCode c) :
    IsClass (app LEANQUOTE c) := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hc.1 hc.2
  have ht : (LeanCode.ofCodeTerm t).code = t.code := LeanCode.ofCodeTerm_code t
  rw [← ht, leanquote_code]
  exact ⟨LeanCode.ofCodeTerm t, rfl⟩

theorem isComp_leanquote {c : Completion} (hc : IsCode c) :
    IsComp (app LEANQUOTE c) :=
  isClass_leanquote hc

theorem leval_classOf (c : LeanCode) :
    app LEVAL (classOf c) = leanSem c :=
  evalClass_classOf (fun _ _ h => h) c

theorem leval_leanquote {c : Completion} (hc : IsCode c) :
    app LEVAL (app LEANQUOTE c) = app (embed EVAL) c := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hc.1 hc.2
  have ht : (LeanCode.ofCodeTerm t).code = t.code := LeanCode.ofCodeTerm_code t
  have hs : leanSem (LeanCode.ofCodeTerm t) = embed t.denote := leanSem_ofCodeTerm t
  rw [← ht, leanquote_code, leval_classOf, hs, ht]
  exact (CompletedHuffmanGame.eval_val codeShapeL codeShapeR t).symm

theorem lapp_leanquote {a b : Completion} (ha : IsCode a) (hb : IsCode b) :
    app (app LAPP (app LEANQUOTE a)) (app LEANQUOTE b) =
      app LEANQUOTE (app (app (embed QAPP) a) b) := by
  obtain ⟨ta, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR ha.1 ha.2
  obtain ⟨tb, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hb.1 hb.2
  have hta : (LeanCode.ofCodeTerm ta).code = ta.code := LeanCode.ofCodeTerm_code ta
  have htb : (LeanCode.ofCodeTerm tb).code = tb.code := LeanCode.ofCodeTerm_code tb
  rw [← hta, ← htb, leanquote_code, leanquote_code, lapp_classOf,
    Completion.app_embed, Completion.app_embed]
  exact (leanquote_code (.qapp (LeanCode.ofCodeTerm ta) (LeanCode.ofCodeTerm tb))).symm

/-! ## Evaluation, proposition, test, and predicate laws -/

theorem lprop_classOf (c : LeanCode) :
    app LPROP (classOf c) = propClassOf c := by
  refine evalClass_classOf (fun a b hab => ?_) c
  unfold leanRel at hab
  unfold propClassOf leanLe
  simp only [hab]

theorem ltest_classOf (c : LeanCode) :
    app LTEST (classOf c) = I :=
  evalClass_classOf (fun _ _ _ => rfl) c

theorem isClass_ltest (x : Completion) (hx : IsClass x) :
    app LTEST x = I := by
  obtain ⟨c, rfl⟩ := hx
  exact ltest_classOf c

theorem ltest_bot : app LTEST BOT = BOT := evalClass_bot _
theorem ltest_top : app LTEST TOP = TOP := evalClass_top _
theorem leval_bot : app LEVAL BOT = BOT := evalClass_bot _
theorem leval_top : app LEVAL TOP = TOP := evalClass_top _
theorem lprop_bot : app LPROP BOT = BOT := evalClass_bot _
theorem lprop_top : app LPROP TOP = TOP := evalClass_top _

theorem additive_LTEST : Completed.additive LTEST := additive_evalClass _
theorem additive_LEVAL : Completed.additive LEVAL := additive_evalClass _
theorem additive_LPROP : Completed.additive LPROP := additive_evalClass _

theorem isComp_imp_isClass {x : Completion} (hx : IsComp x) : IsClass x := hx

theorem isClass_lapp {f x : Completion} (hf : IsClass f) (hx : IsClass x) :
    IsClass (app (app LAPP f) x) := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cx, rfl⟩ := hx
  exact ⟨.qapp cf cx, lapp_classOf cf cx⟩

theorem isComp_lapp {f x : Completion} (hf : IsComp f) (hx : IsComp x) :
    IsComp (app (app LAPP f) x) :=
  isClass_lapp hf hx

theorem isClass_LI : IsClass LI := ⟨.lit .i, li_eq_classOf⟩
theorem isClass_LK : IsClass LK := ⟨.lit .k, lk_eq_classOf⟩
theorem isClass_LS : IsClass LS := ⟨.lit .s, ls_eq_classOf⟩
theorem isClass_LB : IsClass LB := ⟨.lit .b, lb_eq_classOf⟩
theorem isClass_LC : IsClass LC := ⟨.lit .c, lc_eq_classOf⟩
theorem isClass_LTRUE : IsClass LTRUE := isClass_LK
theorem isClass_LFALSE : IsClass LFALSE := ⟨.lit .f, lfalse_eq_classOf⟩
theorem isClass_LQUOT : IsClass LQUOT := ⟨.atom 0, rfl⟩
theorem isClass_LQMAKE : IsClass LQMAKE := ⟨.atom 1, rfl⟩
theorem isClass_LQLIFT : IsClass LQLIFT := ⟨.atom 2, rfl⟩
theorem isClass_LCHOICE : IsClass LCHOICE := ⟨.atom 3, rfl⟩

theorem isComp_LI : IsComp LI := isClass_LI
theorem isComp_LK : IsComp LK := isClass_LK
theorem isComp_LS : IsComp LS := isClass_LS
theorem isComp_LB : IsComp LB := isClass_LB
theorem isComp_LC : IsComp LC := isClass_LC
theorem isComp_LTRUE : IsComp LTRUE := isClass_LTRUE
theorem isComp_LFALSE : IsComp LFALSE := isClass_LFALSE

theorem isClass_imp_isCodeJoin {x : Completion} (hx : IsClass x) : IsCodeJoin x := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨{ d | leanRel c d }, rfl⟩

theorem additive_lapp_of_isCodeJoin {f : Completion} (hf : IsCodeJoin f) :
    Completed.additive (app LAPP f) := by
  obtain ⟨E, rfl⟩ := hf
  intro x y
  have hsapp : app (app (embed SAPP) (pack E)) (x ⊔ y) =
      app (app (embed SAPP) (pack E)) x ⊔ app (app (embed SAPP) (pack E)) y := by
    apply Completion.ext_app; intro g
    rw [sapp_apply, Completion.sup_app, sapp_apply, sapp_apply, pack_apply, pack_apply,
      pack_apply]
    have hcomp : ∀ c : LeanCode,
        app (comp (x ⊔ y) (comp (app B g) (embed QAPP))) (embed c.code) =
          app (comp x (comp (app B g) (embed QAPP))) (embed c.code) ⊔
            app (comp y (comp (app B g) (embed QAPP))) (embed c.code) := fun c => by
      rw [Completion.comp_apply (x ⊔ y), Completion.comp_apply x, Completion.comp_apply y,
        Completion.sup_app]
    simp_rw [hcomp, iSup_sup_eq]
  rw [lapp_apply, hsapp, leanclose_sup, lapp_apply, lapp_apply]

theorem additive_lapp_of_isClass {f : Completion} (hf : IsClass f) :
    Completed.additive (app LAPP f) :=
  additive_lapp_of_isCodeJoin (isClass_imp_isCodeJoin hf)

/-! ## Combinator and quotient equations under `LAPP` -/

theorem lapp_LI {x : Completion} (hx : IsClass x) :
    app (app LAPP LI) x = x := by
  obtain ⟨cx, rfl⟩ := hx
  rw [li_eq_classOf, lapp_classOf]
  refine (classOf_eq_iff _ _).mpr ?_
  unfold leanRel
  rw [leanSem_qapp, leanSem_lit]
  exact Completion.identity_apply _

theorem lapp_LK {x y : Completion} (hx : IsClass x) (hy : IsClass y) :
    app (app LAPP (app (app LAPP LK) x)) y = x := by
  obtain ⟨cx, rfl⟩ := hx
  obtain ⟨cy, rfl⟩ := hy
  rw [lk_eq_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff _ _).mpr ?_
  unfold leanRel
  rw [leanSem_qapp, leanSem_qapp, leanSem_lit]
  exact Completion.k_apply _ _

theorem lapp_LB {f g x : Completion} (hf : IsClass f) (hg : IsClass g) (hx : IsClass x) :
    app (app LAPP (app (app LAPP (app (app LAPP LB) f)) g)) x =
      app (app LAPP f) (app (app LAPP g) x) := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cg, rfl⟩ := hg
  obtain ⟨cx, rfl⟩ := hx
  rw [lb_eq_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff _ _).mpr ?_
  unfold leanRel
  simp only [leanSem_qapp, leanSem_lit]
  exact b_apply _ _ _

theorem lapp_LC {f x y : Completion} (hf : IsClass f) (hx : IsClass x) (hy : IsClass y) :
    app (app LAPP (app (app LAPP (app (app LAPP LC) f)) x)) y =
      app (app LAPP (app (app LAPP f) y)) x := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cx, rfl⟩ := hx
  obtain ⟨cy, rfl⟩ := hy
  rw [lc_eq_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff _ _).mpr ?_
  unfold leanRel
  simp only [leanSem_qapp, leanSem_lit]
  exact Completion.tran_apply _ _ _

theorem lapp_LS {f g x : Completion} (hf : IsClass f) (hg : IsClass g) (hx : IsClass x) :
    app (app LAPP (app (app LAPP (app (app LAPP LS) f)) g)) x =
      app (app LAPP (app (app LAPP f) x)) (app (app LAPP g) x) := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cg, rfl⟩ := hg
  obtain ⟨cx, rfl⟩ := hx
  rw [ls_eq_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf,
    lapp_classOf]
  refine (classOf_eq_iff _ _).mpr ?_
  unfold leanRel
  simp only [leanSem_qapp, leanSem_lit]
  exact Completion.subs_apply _ _ _

theorem lapp_LQLIFT_LQMAKE {f x : Completion} (hf : IsClass f) (hx : IsClass x) :
    app (app LAPP (app (app LAPP LQLIFT) f)) (app (app LAPP LQMAKE) x) =
      app (app LAPP f) x := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cx, rfl⟩ := hx
  rw [LQLIFT, LQMAKE, lapp_classOf, lapp_classOf, lapp_classOf, lapp_classOf]
  refine (classOf_eq_iff _ _).mpr ?_
  unfold leanRel
  simp only [leanSem_qapp]
  change app (app I (leanSem cf)) (app I (leanSem cx)) = app (leanSem cf) (leanSem cx)
  rw [Completion.identity_apply, Completion.identity_apply]

/-! ## `LEVAL` and `LPROP` laws -/

theorem leval_lapp {f x : Completion} (hf : IsComp f) (hx : IsComp x) :
    app LEVAL (app (app LAPP f) x) = app (app LEVAL f) (app LEVAL x) := by
  obtain ⟨cf, rfl⟩ := hf
  obtain ⟨cx, rfl⟩ := hx
  rw [lapp_classOf, leval_classOf, leval_classOf, leval_classOf, leanSem_qapp]

theorem leval_LI : app LEVAL LI = I := by rw [li_eq_classOf, leval_classOf]; rfl
theorem leval_LK : app LEVAL LK = K := by rw [lk_eq_classOf, leval_classOf]; rfl
theorem leval_LS : app LEVAL LS = S := by rw [ls_eq_classOf, leval_classOf]; rfl
theorem leval_LB : app LEVAL LB = B := by rw [lb_eq_classOf, leval_classOf]; rfl
theorem leval_LC : app LEVAL LC = C := by rw [lc_eq_classOf, leval_classOf]; rfl
theorem leval_LTRUE : app LEVAL LTRUE = K := leval_LK
theorem leval_LFALSE : app LEVAL LFALSE = F := by rw [lfalse_eq_classOf, leval_classOf]; rfl

private theorem probe_lit_f :
    app (app (leanSem (.lit .f)) I) BOT = BOT := by
  rw [leanSem_lit, Completion.app_embed, Completion.app_embed]
  exact congrArg embed (Behavior.falseSelector_apply _ _)

private theorem probe_lit_k :
    app (app (leanSem (.lit .k)) I) BOT = I := by
  rw [leanSem_lit, Completion.app_embed, Completion.app_embed]
  exact congrArg embed (Behavior.k_apply _ _)

theorem lprop_LFALSE_le {x : Completion} (hx : IsClass x) :
    app LPROP LFALSE ≤ app LPROP x := by
  obtain ⟨cx, rfl⟩ := hx
  rw [lfalse_eq_classOf, lprop_classOf, lprop_classOf, propClassOf_le_iff]
  unfold leanLe
  rw [probe_lit_f]
  exact Completion.embed_bot_le _

theorem lprop_LFALSE_le_LTRUE :
    app LPROP LFALSE ≤ app LPROP LTRUE :=
  lprop_LFALSE_le isClass_LTRUE

theorem lprop_LTRUE_not_le_LFALSE :
    ¬ (app LPROP LTRUE ≤ app LPROP LFALSE) := by
  rw [ltrue_eq_classOf, lfalse_eq_classOf, lprop_classOf, lprop_classOf, propClassOf_le_iff]
  unfold leanLe
  rw [probe_lit_k, probe_lit_f, embed_bot_eq]
  intro h
  exact identity_ne_bot (le_bot_iff.mp h)

/-! ## Closedness (`Completed.Closed`) via arithmetical diagrams -/

section Closedness

open Hstar.EffectiveHierarchy Hstar.QLess Hstar.PartrecCompiler
open Hstar.Observation.Completion.Profile

private def behIdx (b : Behavior) : ℕ :=
  Classical.choose (onto b)

private theorem val_behIdx (b : Behavior) : val (behIdx b) = b :=
  Classical.choose_spec (onto b)

private def encodeLeanCode : LeanCode → ℕ
  | .qbot => 0
  | .qtop => 1
  | .lit .i => 2
  | .lit .k => 3
  | .lit .f => 4
  | .lit .s => 5
  | .lit .b => 6
  | .lit .c => 7
  | .atom n => 3 * n + 8
  | .qjoin l r => (3 * Nat.pair (encodeLeanCode l) (encodeLeanCode r) + 1) + 8
  | .qapp l r => (3 * Nat.pair (encodeLeanCode l) (encodeLeanCode r) + 2) + 8

private def decodeLeanCode : ℕ → LeanCode
  | 0 => .qbot
  | 1 => .qtop
  | 2 => .lit .i
  | 3 => .lit .k
  | 4 => .lit .f
  | 5 => .lit .s
  | 6 => .lit .b
  | 7 => .lit .c
  | n + 8 =>
    let q := n / 3
    let r := n % 3
    if r = 0 then .atom q
    else
      have _hl : q.unpair.1 < n + 8 := by
        have h1 : q.unpair.1 ≤ q := Nat.unpair_left_le q
        have h2 : q ≤ n := Nat.div_le_self n 3
        omega
      have _hr : q.unpair.2 < n + 8 := by
        have h1 : q.unpair.2 ≤ q := Nat.unpair_right_le q
        have h2 : q ≤ n := Nat.div_le_self n 3
        omega
      if r = 1 then .qjoin (decodeLeanCode q.unpair.1) (decodeLeanCode q.unpair.2)
      else .qapp (decodeLeanCode q.unpair.1) (decodeLeanCode q.unpair.2)

private theorem decodeLeanCode_encodeLeanCode (c : LeanCode) :
    decodeLeanCode (encodeLeanCode c) = c := by
  induction c with
  | qbot => simp [encodeLeanCode, decodeLeanCode]
  | qtop => simp [encodeLeanCode, decodeLeanCode]
  | lit x => cases x <;> simp [encodeLeanCode, decodeLeanCode]
  | atom n =>
    change decodeLeanCode (3 * n + 8) = .atom n
    rw [decodeLeanCode]
    simp [Nat.mul_div_right _ (by decide : 0 < 3), Nat.mul_mod_right]
  | qjoin l r ihl ihr =>
    let p := Nat.pair (encodeLeanCode l) (encodeLeanCode r)
    change decodeLeanCode ((3 * p + 1) + 8) = .qjoin l r
    rw [decodeLeanCode]
    have hdiv : (3 * p + 1) / 3 = p := by omega
    have hmod : (3 * p + 1) % 3 = 1 := by omega
    simp only [hdiv, hmod, Nat.one_ne_zero, ↓reduceIte, p, Nat.unpair_pair, ihl, ihr]
  | qapp l r ihl ihr =>
    let p := Nat.pair (encodeLeanCode l) (encodeLeanCode r)
    change decodeLeanCode ((3 * p + 2) + 8) = .qapp l r
    rw [decodeLeanCode]
    have hdiv : (3 * p + 2) / 3 = p := by omega
    have hmod : (3 * p + 2) % 3 = 2 := by omega
    simp only [hdiv, hmod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, p, Nat.unpair_pair, ihl, ihr]

private def natCodeIdx : ℕ → ℕ
  | 0 => encodeTerm .k
  | n + 1 => appIndex (encodeTerm .inr) (natCodeIdx n)

private theorem primrec_natCodeIdx : Primrec natCodeIdx := by
  have hrec := Primrec.nat_rec (Primrec.const (α := Unit) (encodeTerm .k))
    ((primrec_appIndex.comp (Primrec.const (encodeTerm .inr))
      (Primrec.snd.comp Primrec.snd)).to₂)
  exact (hrec.comp (Primrec.const ()) Primrec.id).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (appIndex (encodeTerm .inr)) ih

private theorem val_natCodeIdx (n : ℕ) : val (natCodeIdx n) = natCode n := by
  induction n with
  | zero => exact val_encode .k
  | succ n ih =>
    rw [natCodeIdx, val_app, val_encode, ih]; rfl

private def mkMatchNatSucc : Behavior :=
  lam2 (v0 ⋆ cst ⊥ ⋆ v1)

private theorem mkMatchNatSucc_apply (mn : Behavior) :
    ap mkMatchNatSucc mn = lam1 (v0 ⋆ cst ⊥ ⋆ cst mn) := by
  apply Behavior.ext; intro x
  unfold mkMatchNatSucc; beta

private def matchNatIdx : ℕ → ℕ
  | 0 => behIdx (matchNat 0)
  | n + 1 => appIndex (behIdx mkMatchNatSucc) (matchNatIdx n)

private theorem primrec_matchNatIdx : Primrec matchNatIdx := by
  have hrec := Primrec.nat_rec (Primrec.const (α := Unit) (behIdx (matchNat 0)))
    ((primrec_appIndex.comp (Primrec.const (behIdx mkMatchNatSucc))
      (Primrec.snd.comp Primrec.snd)).to₂)
  exact (hrec.comp (Primrec.const ()) Primrec.id).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (appIndex (behIdx mkMatchNatSucc)) ih

private theorem val_matchNatIdx (n : ℕ) : val (matchNatIdx n) = matchNat n := by
  induction n with
  | zero => exact val_behIdx (matchNat 0)
  | succ n ih =>
    rw [matchNatIdx, val_app, val_behIdx, ih, mkMatchNatSucc_apply]
    rfl

private def mkTri3 : Behavior :=
  lam4 (v0 ⋆ v3)

private theorem mkTri3_apply (t : Behavior) : ap mkTri3 t = tri3 t := by
  apply Behavior.ext; intro f; apply Behavior.ext; intro g; apply Behavior.ext; intro h
  unfold mkTri3 tri3; beta_step; rfl

private def mkAtomCode : Behavior :=
  lam1 (cst (Algebra.denote .inl) ⋆ (cst (Algebra.denote .inl) ⋆
    (cst (Algebra.denote .inl) ⋆ (cst mkTri3 ⋆ v0))))

private theorem mkAtomCode_apply (t : Behavior) :
    ap mkAtomCode t = Behavior.inl (Behavior.inl (Behavior.inl (tri3 t))) := by
  unfold mkAtomCode; beta_step
  change Behavior.inl (Behavior.inl (Behavior.inl (ap mkTri3 t))) = _
  rw [mkTri3_apply]

private def mkMatchInl : Behavior :=
  lam2 (v0 ⋆ v1 ⋆ cst (ap (Algebra.denote .k) ⊥))

private theorem mkMatchInl_apply (h : Behavior) : ap mkMatchInl h = matchInl h := by
  apply Behavior.ext; intro x
  unfold mkMatchInl matchInl; beta_step; rfl

private def mkMatchInr : Behavior :=
  lam2 (v0 ⋆ cst (ap (Algebra.denote .k) ⊥) ⋆ v1)

private theorem mkMatchInr_apply (h : Behavior) : ap mkMatchInr h = matchInr h := by
  apply Behavior.ext; intro x
  unfold mkMatchInr matchInr; beta_step; rfl

private def mkMatchPairBody : Behavior :=
  lam4 (v3 ⋆ v1 ⋆ (v2 ⋆ v0))

private theorem mkMatchPairBody_apply (ml mr : Behavior) :
    ap (ap mkMatchPairBody ml) mr = lam2 (cst ml ⋆ v1 ⋆ (cst mr ⋆ v0)) := by
  apply Behavior.ext; intro a; apply Behavior.ext; intro b
  unfold mkMatchPairBody; beta_step; rfl

private def mkMatchPair : Behavior :=
  lam3 (v0 ⋆ (cst mkMatchPairBody ⋆ v2 ⋆ v1))

private theorem mkMatchPair_apply (ml mr : Behavior) :
    ap (ap mkMatchPair ml) mr = matchPair ml mr := by
  apply Behavior.ext; intro x
  unfold mkMatchPair matchPair; beta_step
  change ap x (ap (ap mkMatchPairBody ml) mr) = ap x (lam2 (cst ml ⋆ v1 ⋆ (cst mr ⋆ v0)))
  rw [mkMatchPairBody_apply]

private def mkMatchAtomInner : Behavior :=
  lam2 (v0 ⋆ cst (ap (Algebra.denote .k) ⊥) ⋆ cst (ap (Algebra.denote .k) ⊥) ⋆ v1)

private theorem mkMatchAtomInner_apply (mn : Behavior) :
    ap mkMatchAtomInner mn = matchAtomInner mn := by
  apply Behavior.ext; intro x
  unfold mkMatchAtomInner matchAtomInner; beta_step; rfl

private def mkMatchAtom' : Behavior :=
  lam1 (cst mkMatchInl ⋆ (cst mkMatchInl ⋆ (cst mkMatchInl ⋆ (cst mkMatchAtomInner ⋆ v0))))

private theorem mkMatchAtom'_apply (mn : Behavior) :
    ap mkMatchAtom' mn = matchInl (matchInl (matchInl (matchAtomInner mn))) := by
  unfold mkMatchAtom'; beta_step
  change ap mkMatchInl (ap mkMatchInl (ap mkMatchInl (ap mkMatchAtomInner mn))) = _
  rw [mkMatchAtomInner_apply, mkMatchInl_apply, mkMatchInl_apply, mkMatchInl_apply]

private def mkMatchQJoin : Behavior :=
  lam2 (cst mkMatchInl ⋆ (cst mkMatchInl ⋆ (cst mkMatchInr ⋆ (cst mkMatchPair ⋆ v1 ⋆ v0))))

private theorem mkMatchQJoin_apply (ml mr : Behavior) :
    ap (ap mkMatchQJoin ml) mr =
      matchInl (matchInl (matchInr (matchPair ml mr))) := by
  unfold mkMatchQJoin; beta_step
  change ap mkMatchInl (ap mkMatchInl (ap mkMatchInr (ap (ap mkMatchPair ml) mr))) = _
  rw [mkMatchPair_apply, mkMatchInr_apply, mkMatchInl_apply, mkMatchInl_apply]

private def mkMatchQApp : Behavior :=
  lam2 (cst mkMatchInl ⋆ (cst mkMatchInr ⋆ (cst mkMatchPair ⋆ v1 ⋆ v0)))

private theorem mkMatchQApp_apply (ml mr : Behavior) :
    ap (ap mkMatchQApp ml) mr =
      matchInl (matchInr (matchPair ml mr)) := by
  unfold mkMatchQApp; beta_step
  change ap mkMatchInl (ap mkMatchInr (ap (ap mkMatchPair ml) mr)) = _
  rw [mkMatchPair_apply, mkMatchInr_apply, mkMatchInl_apply]

/-- Generic strong-recursion builder matching `decodeLeanCode`'s case split. -/
private def leanRecIdx (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (fAtom : ℕ → ℕ)
    (opJoin opApp : ℕ) : ℕ → ℕ
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | 4 => c4
  | 5 => c5
  | 6 => c6
  | 7 => c7
  | n + 8 =>
    let q := n / 3
    let r := n % 3
    if r = 0 then fAtom q
    else
      have _hl : q.unpair.1 < n + 8 := by
        have h1 : q.unpair.1 ≤ q := Nat.unpair_left_le q
        have h2 : q ≤ n := Nat.div_le_self n 3
        omega
      have _hr : q.unpair.2 < n + 8 := by
        have h1 : q.unpair.2 ≤ q := Nat.unpair_right_le q
        have h2 : q ≤ n := Nat.div_le_self n 3
        omega
      let a := leanRecIdx c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp q.unpair.1
      let b := leanRecIdx c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp q.unpair.2
      if r = 1 then appIndex (appIndex opJoin a) b
      else appIndex (appIndex opApp a) b

private def leanRecStep (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (fAtom : ℕ → ℕ)
    (opJoin opApp : ℕ) (h : List ℕ) : ℕ :=
  let m := h.length
  if m = 0 then c0
  else if m = 1 then c1
  else if m = 2 then c2
  else if m = 3 then c3
  else if m = 4 then c4
  else if m = 5 then c5
  else if m = 6 then c6
  else if m = 7 then c7
  else
    let n := m - 8
    let q := n / 3
    let r := n % 3
    if r = 0 then fAtom q
    else
      let a := h[q.unpair.1]?.getD 0
      let b := h[q.unpair.2]?.getD 0
      if r = 1 then appIndex (appIndex opJoin a) b
      else appIndex (appIndex opApp a) b

private theorem primrec_leanRecStep (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    {fAtom : ℕ → ℕ} (hfAtom : Primrec fAtom) (opJoin opApp : ℕ) :
    Primrec (leanRecStep c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp) := by
  have hm : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have hn : Primrec fun h : List ℕ => h.length - 8 := Primrec.nat_sub.comp hm (Primrec.const 8)
  have hq : Primrec fun h : List ℕ => (h.length - 8) / 3 := Primrec.nat_div.comp hn (Primrec.const 3)
  have hr : Primrec fun h : List ℕ => (h.length - 8) % 3 := Primrec.nat_mod.comp hn (Primrec.const 3)
  have hval {f : List ℕ → ℕ} (hf : Primrec f) : Primrec fun h => h[f h]?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hf) (Primrec.const 0)
  have ha := hval (Primrec.fst.comp (Primrec.unpair.comp hq))
  have hb := hval (Primrec.snd.comp (Primrec.unpair.comp hq))
  have hcase (k v : ℕ) {rest : List ℕ → ℕ} (hrest : Primrec rest) :
      Primrec fun h : List ℕ => if h.length = k then v else rest h :=
    Primrec.ite (Primrec.eq.comp hm (Primrec.const k)) (Primrec.const v) hrest
  unfold leanRecStep
  refine hcase 0 c0 (hcase 1 c1 (hcase 2 c2 (hcase 3 c3 (hcase 4 c4
    (hcase 5 c5 (hcase 6 c6 (hcase 7 c7 ?_)))))))
  exact Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (hfAtom.comp hq)
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
      (primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const opJoin) ha) hb)
      (primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const opApp) ha) hb))

private theorem primrec_leanRecIdx (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    {fAtom : ℕ → ℕ} (hfAtom : Primrec fAtom) (opJoin opApp : ℕ) :
    Primrec (leanRecIdx c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp) := by
  have hs : Primrec₂ fun (_ : Unit) (h : List ℕ) =>
      some (leanRecStep c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp h) :=
    (Primrec.option_some.comp
      ((primrec_leanRecStep c0 c1 c2 c3 c4 c5 c6 c7 hfAtom opJoin opApp).comp Primrec.snd)).to₂
  refine (Primrec.nat_strong_rec (fun (_ : Unit) =>
      leanRecIdx c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp) hs fun _ m => ?_).comp
    (Primrec.const ()) Primrec.id
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | n
  · simp [leanRecStep, leanRecIdx]
  · simp [leanRecStep, leanRecIdx]
  · simp [leanRecStep, leanRecIdx]
  · simp [leanRecStep, leanRecIdx]
  · simp [leanRecStep, leanRecIdx]
  · simp [leanRecStep, leanRecIdx]
  · simp [leanRecStep, leanRecIdx]
  · simp [leanRecStep, leanRecIdx]
  · change some (leanRecStep c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp
        ((List.range (n + 8)).map (leanRecIdx c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp))) =
      some (leanRecIdx c0 c1 c2 c3 c4 c5 c6 c7 fAtom opJoin opApp (n + 8))
    have hl : (n / 3).unpair.1 < n + 8 := by
      have h1 := Nat.unpair_left_le (n / 3)
      have h2 := Nat.div_le_self n 3
      omega
    have hr : (n / 3).unpair.2 < n + 8 := by
      have h1 := Nat.unpair_right_le (n / 3)
      have h2 := Nat.div_le_self n 3
      omega
    simp only [leanRecStep, leanRecIdx, List.length_map, List.length_range,
      show n + 8 ≠ 0 by omega, show n + 8 ≠ 1 by omega, show n + 8 ≠ 2 by omega,
      show n + 8 ≠ 3 by omega, show n + 8 ≠ 4 by omega, show n + 8 ≠ 5 by omega,
      show n + 8 ≠ 6 by omega, show n + 8 ≠ 7 by omega, ↓reduceIte,
      Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range hl, List.getElem?_range hr,
      Option.map_some, Option.getD_some]

private def leanCodeIdx : ℕ → ℕ :=
  leanRecIdx
    (behIdx LeanCode.qbot.code)
    (behIdx LeanCode.qtop.code)
    (behIdx (LeanCode.lit .i).code)
    (behIdx (LeanCode.lit .k).code)
    (behIdx (LeanCode.lit .f).code)
    (behIdx (LeanCode.lit .s).code)
    (behIdx (LeanCode.lit .b).code)
    (behIdx (LeanCode.lit .c).code)
    (fun q => appIndex (behIdx mkAtomCode) (natCodeIdx q))
    (behIdx QJOIN)
    (behIdx QAPP)

private theorem primrec_leanCodeIdx : Primrec leanCodeIdx :=
  primrec_leanRecIdx _ _ _ _ _ _ _ _
    (primrec_appIndex.comp (Primrec.const _) primrec_natCodeIdx) _ _

private theorem val_leanCodeIdx (m : ℕ) : val (leanCodeIdx m) = (decodeLeanCode m).code := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [leanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · change val (leanCodeIdx (n + 8)) = (decodeLeanCode (n + 8)).code
      conv_lhs => rw [leanCodeIdx, leanRecIdx]
      rw [decodeLeanCode]
      dsimp only
      split_ifs with h0 h1
      · rw [val_app, val_behIdx, val_natCodeIdx, mkAtomCode_apply]; rfl
      · have hl : (n / 3).unpair.1 < n + 8 := by
          have := Nat.unpair_left_le (n / 3); have := Nat.div_le_self n 3; omega
        have hr : (n / 3).unpair.2 < n + 8 := by
          have := Nat.unpair_right_le (n / 3); have := Nat.div_le_self n 3; omega
        rw [val_app, val_app, val_behIdx]
        change ap (ap QJOIN (val (leanCodeIdx _))) (val (leanCodeIdx _)) = _
        rw [ih _ hl, ih _ hr]; rfl
      · have hl : (n / 3).unpair.1 < n + 8 := by
          have := Nat.unpair_left_le (n / 3); have := Nat.div_le_self n 3; omega
        have hr : (n / 3).unpair.2 < n + 8 := by
          have := Nat.unpair_right_le (n / 3); have := Nat.div_le_self n 3; omega
        rw [val_app, val_app, val_behIdx]
        change ap (ap QAPP (val (leanCodeIdx _))) (val (leanCodeIdx _)) = _
        rw [ih _ hl, ih _ hr]; rfl

private def boxCodeIdx (m : ℕ) : ℕ :=
  appIndex (encodeTerm .box) (leanCodeIdx m)

private theorem primrec_boxCodeIdx : Primrec boxCodeIdx :=
  primrec_appIndex.comp (Primrec.const _) primrec_leanCodeIdx

private theorem val_boxCodeIdx (m : ℕ) :
    embed (val (boxCodeIdx m)) = app BOX (embed (decodeLeanCode m).code) := by
  rw [boxCodeIdx, val_app, val_encode, val_leanCodeIdx, Completion.app_embed]

private def matchLeanCodeIdx : ℕ → ℕ :=
  leanRecIdx
    (behIdx (matchLeanCode .qbot))
    (behIdx (matchLeanCode .qtop))
    (behIdx (matchLeanCode (.lit .i)))
    (behIdx (matchLeanCode (.lit .k)))
    (behIdx (matchLeanCode (.lit .f)))
    (behIdx (matchLeanCode (.lit .s)))
    (behIdx (matchLeanCode (.lit .b)))
    (behIdx (matchLeanCode (.lit .c)))
    (fun q => appIndex (behIdx mkMatchAtom') (matchNatIdx q))
    (behIdx mkMatchQJoin)
    (behIdx mkMatchQApp)

private theorem primrec_matchLeanCodeIdx : Primrec matchLeanCodeIdx :=
  primrec_leanRecIdx _ _ _ _ _ _ _ _
    (primrec_appIndex.comp (Primrec.const _) primrec_matchNatIdx) _ _

private theorem val_matchLeanCodeIdx (m : ℕ) :
    val (matchLeanCodeIdx m) = matchLeanCode (decodeLeanCode m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · simp [matchLeanCodeIdx, leanRecIdx, decodeLeanCode, val_behIdx]
    · change val (matchLeanCodeIdx (n + 8)) = matchLeanCode (decodeLeanCode (n + 8))
      conv_lhs => rw [matchLeanCodeIdx, leanRecIdx]
      rw [decodeLeanCode]
      dsimp only
      split_ifs with h0 h1
      · rw [val_app, val_behIdx, val_matchNatIdx, mkMatchAtom'_apply]; rfl
      · have hl : (n / 3).unpair.1 < n + 8 := by
          have := Nat.unpair_left_le (n / 3); have := Nat.div_le_self n 3; omega
        have hr : (n / 3).unpair.2 < n + 8 := by
          have := Nat.unpair_right_le (n / 3); have := Nat.div_le_self n 3; omega
        rw [val_app, val_app, val_behIdx]
        change ap (ap mkMatchQJoin (val (matchLeanCodeIdx _))) (val (matchLeanCodeIdx _)) = _
        rw [ih _ hl, ih _ hr, mkMatchQJoin_apply]; rfl
      · have hl : (n / 3).unpair.1 < n + 8 := by
          have := Nat.unpair_left_le (n / 3); have := Nat.div_le_self n 3; omega
        have hr : (n / 3).unpair.2 < n + 8 := by
          have := Nat.unpair_right_le (n / 3); have := Nat.div_le_self n 3; omega
        rw [val_app, val_app, val_behIdx]
        change ap (ap mkMatchQApp (val (matchLeanCodeIdx _))) (val (matchLeanCodeIdx _)) = _
        rw [ih _ hl, ih _ hr, mkMatchQApp_apply]; rfl

private def guardHeadIdx (m : ℕ) : ℕ :=
  appIndex (encodeTerm .c) (appIndex (appIndex (encodeTerm .c) (encodeTerm .identity))
    (matchLeanCodeIdx m))

private theorem primrec_guardHeadIdx : Primrec guardHeadIdx :=
  primrec_appIndex.comp (Primrec.const _)
    (primrec_appIndex.comp (Primrec.const _) primrec_matchLeanCodeIdx)

private theorem guard_eq_app_val (m : ℕ) (v : Completion) :
    guard (decodeLeanCode m) v = app (embed (val (guardHeadIdx m))) v := by
  unfold guard
  rw [guardHeadIdx, val_app, val_app, val_app, val_encode, val_encode, val_matchLeanCodeIdx,
    Completion.app_embed, Completion.app_embed, Completion.app_embed]

private def atomSemIdx (q : ℕ) : ℕ :=
  if q = 0 then encodeTerm .k
  else if q = 1 then encodeTerm .identity
  else if q = 2 then encodeTerm .identity
  else if q = 3 then encodeTerm .identity
  else encodeTerm .bottom

private theorem primrec_atomSemIdx : Primrec atomSemIdx := by
  have hcase (k v : ℕ) {f : ℕ → ℕ} (hf : Primrec f) :
      Primrec fun q => if q = k then v else f q :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const k)) (Primrec.const v) hf
  unfold atomSemIdx
  exact hcase 0 _ (hcase 1 _ (hcase 2 _ (hcase 3 _ (Primrec.const _))))

private theorem val_atomSemIdx (q : ℕ) : val (atomSemIdx q) = leanBehavior (.atom q) := by
  rcases q with _ | _ | _ | _ | q <;>
    simp [atomSemIdx, leanBehavior, val_encode, Behavior.denote_bottom]

private def leanSemIdx : ℕ → ℕ :=
  leanRecIdx
    (encodeTerm .bottom)
    (behIdx (Top.top : Behavior))
    (encodeTerm .identity)
    (encodeTerm .k)
    (encodeTerm (.app .k .identity))
    (encodeTerm .s)
    (encodeTerm .b)
    (encodeTerm .c)
    atomSemIdx
    (encodeTerm .j)
    (encodeTerm .identity)

private theorem primrec_leanSemIdx : Primrec leanSemIdx :=
  primrec_leanRecIdx _ _ _ _ _ _ _ _ primrec_atomSemIdx _ _

private theorem val_leanSemIdx (m : ℕ) :
    embed (val (leanSemIdx m)) = leanSem (decodeLeanCode m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_encode, leanSem, leanBehavior,
        Behavior.denote_bottom]
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_behIdx, leanSem, leanBehavior]
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_encode, leanSem, leanBehavior,
        LeanLit.behavior, LeanLit.term]
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_encode, leanSem, leanBehavior,
        LeanLit.behavior, LeanLit.term]
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_encode, leanSem, leanBehavior,
        LeanLit.behavior, LeanLit.term]
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_encode, leanSem, leanBehavior,
        LeanLit.behavior, LeanLit.term]
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_encode, leanSem, leanBehavior,
        LeanLit.behavior, LeanLit.term]
    · simp [leanSemIdx, leanRecIdx, decodeLeanCode, val_encode, leanSem, leanBehavior,
        LeanLit.behavior, LeanLit.term]
    · change embed (val (leanSemIdx (n + 8))) = leanSem (decodeLeanCode (n + 8))
      conv_lhs => rw [leanSemIdx, leanRecIdx]
      rw [decodeLeanCode]
      dsimp only
      split_ifs with h0 h1
      · rw [val_atomSemIdx]; rfl
      · have hl : (n / 3).unpair.1 < n + 8 := by
          have := Nat.unpair_left_le (n / 3); have := Nat.div_le_self n 3; omega
        have hr : (n / 3).unpair.2 < n + 8 := by
          have := Nat.unpair_right_le (n / 3); have := Nat.div_le_self n 3; omega
        rw [val_app, val_app, val_encode, Behavior.j_apply, Completion.embed_sup]
        change embed (val (leanSemIdx _)) ⊔ embed (val (leanSemIdx _)) = _
        rw [ih _ hl, ih _ hr, leanSem_qjoin]
      · have hl : (n / 3).unpair.1 < n + 8 := by
          have := Nat.unpair_left_le (n / 3); have := Nat.div_le_self n 3; omega
        have hr : (n / 3).unpair.2 < n + 8 := by
          have := Nat.unpair_right_le (n / 3); have := Nat.div_le_self n 3; omega
        rw [val_app, val_app, val_encode, Behavior.identity_apply, ← Completion.app_embed]
        change app (embed (val (leanSemIdx _))) (embed (val (leanSemIdx _))) = _
        rw [ih _ hl, ih _ hr, leanSem_qapp]

/-! ### Arithmetical diagrams and `Completed.Closed` -/

private def boxedOracle : OTerm := .app (.const (Algebra.denote .box)) .oracle

private theorem sem_const_eq (b : Behavior) : Semiset.sem (.const b) = embed b :=
  OTerm.osem_const b

private theorem answers_boxedOracle {P : ℕ → Prop} (hp : Coanalytic P) :
    Completion.Answers (Semiset.sem boxedOracle) P := by
  classical
  obtain ⟨t, ht⟩ := QLess.semidecide hp
  refine ⟨Algebra.denote t, fun n => ?_⟩
  have hbox : app (Semiset.sem boxedOracle) (embed (ap (Algebra.denote t) (num n))) =
      app (embed (ap (Algebra.denote t) (num n))) (Semiset.sem .oracle) := by
    rw [boxedOracle, Semiset.sem_app, sem_const_eq]
    generalize Semiset.sem .oracle = o
    approximate_completion
    exact Behavior.box_apply _ _
  have hsem : QLess.sem QLess.qlessTable (.app t (numTerm n)) =
      app (embed (ap (Algebra.denote t) (num n))) (Semiset.sem .oracle) := by
    rw [QLess.sem, QLess.meaning,
      ← Completion.app_osem (QLess.directed_approx QLess.qlessTable),
      OTerm.osem_const]
    have harg : Algebra.denote (.app t (numTerm n)) = ap (Algebra.denote t) (num n) := by
      rw [← denote_numTerm]; rfl
    rw [harg]
  rw [hbox, ← hsem, ht n, QLess.verdict]
  split_ifs <;> rfl

private theorem closed_of_diagram {x : Completion} (hx : Completion.Diagram x) :
    Completed.Closed x := by
  obtain ⟨b, hb⟩ := hx.relative (fun _ hp => answers_boxedOracle hp)
  exact ⟨.app (.const b) boxedOracle, by rw [Semiset.sem_app, sem_const_eq, hb]⟩

private def ArithDiagram {α : Type} [Primcodable α] (G : α → Completion) : Prop :=
  Arithmetical fun _ (p : α × ℕ) => embed (val p.2) ≤ G p.1

private theorem val_le_arith {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Arithmetical fun _ a => val (f a) ≤ val (g a) := by
  have h : Arithmetical fun _ a => ∀ xs : List ℕ, hit (f a) xs → hit (g a) xs :=
    ((hit_arith (hf.comp Primrec.fst) Primrec.snd).imp
      (hit_arith (hg.comp Primrec.fst) Primrec.snd)).all
  refine h.congr fun _ a => ?_
  rw [← Completion.embed_le_iff, below_iff]
  constructor
  · intro hh xs hxs
    exact (hit_iff _ _).mp (hh xs ((hit_iff _ _).mpr hxs))
  · intro hh xs hxs
    exact (hit_iff _ _).mpr (hh xs ((hit_iff _ _).mp hxs))

private theorem arithDiagram_embed {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    ArithDiagram fun a => embed (val (f a)) := by
  refine (val_le_arith Primrec.snd (hf.comp Primrec.fst)).congr fun _ p => ?_
  exact (Completion.embed_le_iff _ _).symm

private theorem arithDiagram_app_embed {α : Type} [Primcodable α] [Inhabited α]
    {m : α → ℕ} (hm : Primrec m) {G : α → Completion} (hG : ArithDiagram G) :
    ArithDiagram fun a => app (embed (val (m a))) (G a) := by
  have hinner : Arithmetical fun _ (q : (α × ℕ) × List ℕ) =>
      ∃ i : ℕ, embed (val i) ≤ G q.1.1 ∧ hit (appIndex (m q.1.1) i) q.2 := by
    have h1 : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) => embed (val r.2) ≤ G r.1.1.1 :=
      hG.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
    have h2 : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) =>
        hit (appIndex (m r.1.1.1) r.2) r.1.2 :=
      hit_arith
        (primrec_appIndex.comp (hm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd)
        (Primrec.snd.comp Primrec.fst)
    exact (h1.conj h2).ex
  have hall : Arithmetical fun _ (p : α × ℕ) =>
      ∀ xs : List ℕ, hit p.2 xs →
        ∃ i : ℕ, embed (val i) ≤ G p.1 ∧ hit (appIndex (m p.1) i) xs :=
    ((hit_arith (Primrec.snd.comp Primrec.fst) Primrec.snd).imp hinner).all
  refine hall.congr fun _ p => ?_
  dsimp only
  rw [below_iff]
  constructor
  · intro hh xs hxs
    obtain ⟨i, hi, hhit⟩ := hh xs ((hit_iff _ _).mpr hxs)
    rw [hit_iff, val_app] at hhit
    exact Completion.embed_app_le le_rfl hi hhit
  · intro hh xs hxs
    have hmem := hh xs ((hit_iff _ _).mp hxs)
    rw [Completion.app_right, Completion.mem_iSup] at hmem
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨i, hi⟩ := onto b.val
    refine ⟨i, by rw [hi]; exact b.property, ?_⟩
    rw [hit_iff, val_app, hi]
    exact hb

private theorem arithDiagram_iSup {α : Type} [Primcodable α] [Inhabited α]
    {P : α × ℕ → Prop} (hP : Arithmetical fun _ q => P q)
    {G : α × ℕ → Completion} (hG : ArithDiagram G) :
    ArithDiagram fun a => ⨆ k : ℕ, ⨆ (_ : P (a, k)), G (a, k) := by
  have hex_i : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) =>
      P (r.1.1.1, r.2) ∧ ∃ i : ℕ, embed (val i) ≤ G (r.1.1.1, r.2) ∧ hit i r.1.2 := by
    have hp : Arithmetical fun _ (r : ((α × ℕ) × List ℕ) × ℕ) => P (r.1.1.1, r.2) :=
      hP.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
    have hf : Arithmetical fun _ (s : (((α × ℕ) × List ℕ) × ℕ) × ℕ) =>
        embed (val s.2) ≤ G (s.1.1.1.1, s.1.2) :=
      hG.comp (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    have hh : Arithmetical fun _ (s : (((α × ℕ) × List ℕ) × ℕ) × ℕ) => hit s.2 s.1.1.2 :=
      hit_arith Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact hp.conj (hf.conj hh).ex
  have hall : Arithmetical fun _ (p : α × ℕ) =>
      ∀ xs : List ℕ, hit p.2 xs →
        ∃ k : ℕ, P (p.1, k) ∧ ∃ i : ℕ, embed (val i) ≤ G (p.1, k) ∧ hit i xs :=
    ((hit_arith (Primrec.snd.comp Primrec.fst) Primrec.snd).imp hex_i.ex).all
  refine hall.congr fun _ p => ?_
  dsimp only
  rw [below_iff]
  constructor
  · intro hh xs hxs
    obtain ⟨k, hk, i, hi, hhit⟩ := hh xs ((hit_iff _ _).mpr hxs)
    rw [Completion.mem_iSup]
    refine ⟨k, (Completion.mem_iSup _ _).mpr ⟨hk, ?_⟩⟩
    exact hi ((hit_iff _ _).mp hhit)
  · intro hh xs hxs
    have hmem := hh xs ((hit_iff _ _).mp hxs)
    rw [Completion.mem_iSup] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [Completion.mem_iSup] at hk
    obtain ⟨hpk, hfk⟩ := hk
    obtain ⟨b, hb, hbf⟩ := (G (p.1, k)).covered hfk
    obtain ⟨i, hi⟩ := onto b
    refine ⟨k, hpk, i, by rw [hi]; exact hbf, ?_⟩
    rw [hit_iff, hi]
    exact hb

private theorem closed_of_arithDiagram {x : Completion}
    (hx : ArithDiagram fun _ : Unit => x) : Completed.Closed x := by
  have ha : Arithmetical fun _ n => embed (val n) ≤ x :=
    hx.comp ((Primrec.const ()).pair Primrec.id)
  exact closed_of_diagram (ha.allSequences.congr fun _ => forall_const _)

private theorem leanRel_arith :
    Arithmetical fun _ (p : ℕ × ℕ) => leanRel (decodeLeanCode p.1) (decodeLeanCode p.2) := by
  have h1 := val_le_arith (primrec_leanSemIdx.comp Primrec.fst)
    (primrec_leanSemIdx.comp Primrec.snd)
  have h2 := val_le_arith (primrec_leanSemIdx.comp Primrec.snd)
    (primrec_leanSemIdx.comp Primrec.fst)
  refine (h1.conj h2).congr fun _ p => ?_
  unfold leanRel
  rw [← val_leanSemIdx, ← val_leanSemIdx, le_antisymm_iff,
    Completion.embed_le_iff, Completion.embed_le_iff]

private theorem leanLe_arith :
    Arithmetical fun _ (p : ℕ × ℕ) => leanLe (decodeLeanCode p.1) (decodeLeanCode p.2) := by
  let probe : ℕ → ℕ := fun n =>
    appIndex (appIndex (leanSemIdx n) (encodeTerm .identity)) (encodeTerm .bottom)
  have hprobe : Primrec probe :=
    primrec_appIndex.comp
      (primrec_appIndex.comp primrec_leanSemIdx (Primrec.const _))
      (Primrec.const _)
  refine (val_le_arith (hprobe.comp Primrec.fst) (hprobe.comp Primrec.snd)).congr fun _ p => ?_
  unfold leanLe
  have hp : ∀ n, embed (val (probe n)) = app (app (leanSem (decodeLeanCode n)) I) BOT := fun n => by
    simp only [probe, val_app, val_encode, ← Completion.app_embed, val_leanSemIdx,
      Behavior.denote_bottom]
  rw [← Completion.embed_le_iff, hp, hp]

private theorem iSup_leanCode_eq_nat (G : LeanCode → Completion) :
    (⨆ c : LeanCode, G c) = ⨆ n : ℕ, G (decodeLeanCode n) := by
  refine le_antisymm ?_ (iSup_le fun n => le_iSup G (decodeLeanCode n))
  refine iSup_le fun c => ?_
  simpa only [decodeLeanCode_encodeLeanCode] using
    le_iSup (fun n => G (decodeLeanCode n)) (encodeLeanCode c)

private theorem arithDiagram_classOf :
    ArithDiagram fun n : ℕ => classOf (decodeLeanCode n) := by
  have h := arithDiagram_iSup
    (P := fun q : ℕ × ℕ => leanRel (decodeLeanCode q.1) (decodeLeanCode q.2))
    leanRel_arith (arithDiagram_embed (primrec_boxCodeIdx.comp Primrec.snd))
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : leanRel (decodeLeanCode p.1) (decodeLeanCode k)),
      embed (val (boxCodeIdx k))) = classOf (decodeLeanCode p.1) := by
    rw [classOf, pack, iSup_leanCode_eq_nat]
    exact iSup_congr fun k => iSup_congr fun _ => val_boxCodeIdx k
  rw [heq]

private theorem arithDiagram_propClassOf :
    ArithDiagram fun n : ℕ => propClassOf (decodeLeanCode n) := by
  have hswap : Primrec (fun q : ℕ × ℕ => (q.2, q.1)) := Primrec.snd.pair Primrec.fst
  have hP : Arithmetical fun _ (q : ℕ × ℕ) => leanLe (decodeLeanCode q.2) (decodeLeanCode q.1) :=
    (leanLe_arith.comp hswap).congr fun _ _ => Iff.rfl
  have h := arithDiagram_iSup
    (P := fun q : ℕ × ℕ => leanLe (decodeLeanCode q.2) (decodeLeanCode q.1))
    hP (arithDiagram_embed (primrec_boxCodeIdx.comp Primrec.snd))
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : leanLe (decodeLeanCode k) (decodeLeanCode p.1)),
      embed (val (boxCodeIdx k))) = propClassOf (decodeLeanCode p.1) := by
    rw [propClassOf, pack, iSup_leanCode_eq_nat]
    exact iSup_congr fun k => iSup_congr fun _ => val_boxCodeIdx k
  rw [heq]

private theorem arith_true {α : Type} [Primcodable α] :
    Arithmetical fun _ (_ : α) => True := by
  have h0 : Primrec fun _ : α => (0 : ℕ) := Primrec.const 0
  have hp : PrimrecPred fun _ : α => True :=
    (Primrec.eq.comp h0 h0).of_eq fun _ => by simp
  exact Arithmetical.ofPrimrecPred hp

theorem closed_classOf (c : LeanCode) : Completed.Closed (classOf c) := by
  refine closed_of_arithDiagram ?_
  have hf : Primrec fun p : Unit × ℕ => (encodeLeanCode c, p.2) :=
    (Primrec.const (encodeLeanCode c)).pair Primrec.snd
  have h := arithDiagram_classOf.comp hf
  refine h.congr fun _ p => ?_
  dsimp only
  rw [decodeLeanCode_encodeLeanCode]

theorem isClass_imp_closed (x : Completion) (hx : IsClass x) : Completed.Closed x := by
  obtain ⟨c, rfl⟩ := hx
  exact closed_classOf c

private theorem closed_evalClass_classOf : Completed.Closed (evalClass classOf) := by
  refine closed_of_arithDiagram ?_
  have hbody : ArithDiagram fun q : Unit × ℕ =>
      app (embed (val (guardHeadIdx q.2))) (classOf (decodeLeanCode q.2)) :=
    arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd)
      (arithDiagram_classOf.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have h := arithDiagram_iSup (P := fun _ : Unit × ℕ => True) arith_true hbody
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : True),
      app (embed (val (guardHeadIdx k))) (classOf (decodeLeanCode k))) =
      evalClass classOf := by
    rw [evalClass, iSup_leanCode_eq_nat]
    refine iSup_congr fun k => ?_
    rw [iSup_pos trivial, ← guard_eq_app_val]
  rw [heq]

theorem closed_LEANCLOSE : Completed.Closed LEANCLOSE := by
  have heq : LEANCLOSE = app (app J I) (evalClass classOf) := by
    rw [LEANCLOSE]
    generalize evalClass classOf = e
    approximate_completion
    exact (Behavior.j_apply _ _).symm
  rw [heq]
  exact Completed.closed_app
    (Completed.closed_app (Completed.closed_embed _) (Completed.closed_embed _))
    closed_evalClass_classOf

theorem closed_LEANQUOTE : Completed.Closed LEANQUOTE :=
  Completed.closed_app
    (Completed.closed_app (Completed.closed_embed _) closed_LEANCLOSE)
    (Completed.closed_embed _)

theorem closed_LAPP : Completed.Closed LAPP :=
  Completed.closed_app
    (Completed.closed_app (Completed.closed_embed _)
      (Completed.closed_app (Completed.closed_embed _) closed_LEANCLOSE))
    closed_sapp

theorem closed_LEVAL : Completed.Closed LEVAL := by
  refine closed_of_arithDiagram ?_
  have hbody : ArithDiagram fun q : Unit × ℕ =>
      app (embed (val (guardHeadIdx q.2))) (embed (val (leanSemIdx q.2))) :=
    arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd)
      (arithDiagram_embed (primrec_leanSemIdx.comp Primrec.snd))
  have h := arithDiagram_iSup (P := fun _ : Unit × ℕ => True) arith_true hbody
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : True),
      app (embed (val (guardHeadIdx k))) (embed (val (leanSemIdx k)))) = LEVAL := by
    rw [LEVAL, evalClass, iSup_leanCode_eq_nat]
    refine iSup_congr fun k => ?_
    rw [iSup_pos trivial, val_leanSemIdx, ← guard_eq_app_val]
  rw [heq]

theorem closed_LPROP : Completed.Closed LPROP := by
  refine closed_of_arithDiagram ?_
  have hbody : ArithDiagram fun q : Unit × ℕ =>
      app (embed (val (guardHeadIdx q.2))) (propClassOf (decodeLeanCode q.2)) :=
    arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd)
      (arithDiagram_propClassOf.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have h := arithDiagram_iSup (P := fun _ : Unit × ℕ => True) arith_true hbody
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : True),
      app (embed (val (guardHeadIdx k))) (propClassOf (decodeLeanCode k))) = LPROP := by
    rw [LPROP, evalClass, iSup_leanCode_eq_nat]
    refine iSup_congr fun k => ?_
    rw [iSup_pos trivial, ← guard_eq_app_val]
  rw [heq]

theorem closed_LTEST : Completed.Closed LTEST := by
  refine closed_of_arithDiagram ?_
  have hbody : ArithDiagram fun q : Unit × ℕ =>
      app (embed (val (guardHeadIdx q.2))) (embed (val (encodeTerm .identity))) :=
    arithDiagram_app_embed (primrec_guardHeadIdx.comp Primrec.snd)
      (arithDiagram_embed (Primrec.const (encodeTerm .identity)))
  have h := arithDiagram_iSup (P := fun _ : Unit × ℕ => True) arith_true hbody
  refine h.congr fun _ p => ?_
  dsimp only
  have heq : (⨆ k : ℕ, ⨆ (_ : True),
      app (embed (val (guardHeadIdx k))) (embed (val (encodeTerm .identity)))) = LTEST := by
    rw [LTEST, evalClass, iSup_leanCode_eq_nat]
    refine iSup_congr fun k => ?_
    rw [iSup_pos trivial, val_encode, ← guard_eq_app_val]
  rw [heq]

theorem closed_LI : Completed.Closed LI := by rw [li_eq_classOf]; exact closed_classOf _
theorem closed_LK : Completed.Closed LK := by rw [lk_eq_classOf]; exact closed_classOf _
theorem closed_LS : Completed.Closed LS := by rw [ls_eq_classOf]; exact closed_classOf _
theorem closed_LB : Completed.Closed LB := by rw [lb_eq_classOf]; exact closed_classOf _
theorem closed_LC : Completed.Closed LC := by rw [lc_eq_classOf]; exact closed_classOf _
theorem closed_LTRUE : Completed.Closed LTRUE := closed_LK
theorem closed_LFALSE : Completed.Closed LFALSE := by rw [lfalse_eq_classOf]; exact closed_classOf _
theorem closed_LQUOT : Completed.Closed LQUOT := closed_classOf _
theorem closed_LQMAKE : Completed.Closed LQMAKE := closed_classOf _
theorem closed_LQLIFT : Completed.Closed LQLIFT := closed_classOf _
theorem closed_LCHOICE : Completed.Closed LCHOICE := closed_classOf _

end Closedness

end Hstar.Pomagma.CompletedLean
