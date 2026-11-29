module

public import Hstar.Contextual
public import Hstar.Reduction

/-!
# Computational soundness for contextual observations

Bounded success makes induction on finite observations explicit. S/K
contraction and expansion preserve success in every context, including when
a redex occurs inside a duplicated argument.
-/

@[expose] public section

namespace Hstar.Observation

/-- Success with an explicit bound on the length of the head computation. -/
inductive Within : Nat → Code → List Code → Prop where
  | top (args : List Code) : Within 1 .top args
  | app {n : Nat} {f x : Code} {args : List Code} :
      Within n f (x :: args) → Within (n + 1) (.app f x) args
  | s {n : Nat} {f g x : Code} {args : List Code} :
      Within n (.app (.app f x) (.app g x)) args →
      Within (n + 1) .s (f :: g :: x :: args)
  | k {n : Nat} {x y : Code} {args : List Code} :
      Within n x args → Within (n + 1) .k (x :: y :: args)
  | i {n : Nat} {x : Code} {args : List Code} :
      Within n x args → Within (n + 1) .ident (x :: args)
  | b {n : Nat} {f g x : Code} {args : List Code} :
      Within n (.app f (.app g x)) args → Within (n + 1) .compose (f :: g :: x :: args)
  | w {n : Nat} {f x : Code} {args : List Code} :
      Within n (.app (.app f x) x) args → Within (n + 1) .copy (f :: x :: args)
  | j_left {n : Nat} {x y : Code} {args : List Code} :
      Within n x args → Within (n + 1) .j (x :: y :: args)
  | j_right {n : Nat} {x y : Code} {args : List Code} :
      Within n y args → Within (n + 1) .j (x :: y :: args)

theorem Within.succeeds {n : Nat} {t : Code} {args : List Code} (h : Within n t args) :
    Succeeds t args := by
  induction h with
  | top => exact .top _
  | app _ ih => exact .app ih
  | s _ ih => exact .s ih
  | k _ ih => exact .k ih
  | i _ ih => exact .i ih
  | b _ ih => exact .b ih
  | w _ ih => exact .w ih
  | j_left _ ih => exact .j_left ih
  | j_right _ ih => exact .j_right ih

theorem Succeeds.bounded {t : Code} {args : List Code} (h : Succeeds t args) :
    ∃ n, Within n t args := by
  induction h with
  | top => exact ⟨1, .top _⟩
  | app _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .app hn⟩
  | s _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .s hn⟩
  | k _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .k hn⟩
  | i _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .i hn⟩
  | b _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .b hn⟩
  | w _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .w hn⟩
  | j_left _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .j_left hn⟩
  | j_right _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .j_right hn⟩

/-- Transfer through one fixed head layer using results for shorter observations. -/
theorem Within.fixed_transfer {a b : Code} {n : Nat} {t : Code} {args : List Code}
    (h : Within n t args)
    (ih : ∀ {m f g xs ys}, m < n → Within m f xs → Replace a b f g →
      List.Forall₂ (Replace a b) xs ys → Succeeds g ys)
    {rest : List Code} (hs : List.Forall₂ (Replace a b) args rest) : Succeeds t rest := by
  cases h with
  | top => exact .top _
  | app h => exact .app (ih (Nat.lt_succ_self _) h (.refl a b _) (.cons (.refl a b _) hs))
  | s h =>
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons hx hs => exact .s (ih (Nat.lt_succ_self _) h (.app (.app hf hx) (.app hg hx)) hs)
  | k h =>
    cases hs with
    | cons hx hs =>
      cases hs with
      | cons _ hs => exact .k (ih (Nat.lt_succ_self _) h hx hs)
  | i h =>
    cases hs with
    | cons hx hs => exact .i (ih (Nat.lt_succ_self _) h hx hs)
  | b h =>
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hg hs =>
        cases hs with
        | cons hx hs => exact .b (ih (Nat.lt_succ_self _) h (.app hf (.app hg hx)) hs)
  | w h =>
    cases hs with
    | cons hf hs =>
      cases hs with
      | cons hx hs => exact .w (ih (Nat.lt_succ_self _) h (.app (.app hf hx) hx) hs)
  | j_left h =>
    cases hs with
    | cons hx hs =>
      cases hs with
      | cons _ hs => exact .j_left (ih (Nat.lt_succ_self _) h hx hs)
  | j_right h =>
    cases hs with
    | cons _ hs =>
      cases hs with
      | cons hy hs => exact .j_right (ih (Nat.lt_succ_self _) h hy hs)

/-- Inclusion of successful head traces; this is sufficient for contextual order. -/
def HeadLess (t u : Code) : Prop := ∀ args, Succeeds t args → Succeeds u args

theorem HeadLess.transfer {a b : Code} (hab : HeadLess a b) (n : Nat) :
    ∀ {f g args rest}, Within n f args → Replace a b f g →
      List.Forall₂ (Replace a b) args rest → Succeeds g rest := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f g args rest h ht hs
    have hrec : ∀ {m f g xs ys}, m < n → Within m f xs → Replace a b f g →
        List.Forall₂ (Replace a b) xs ys → Succeeds g ys :=
      fun hm hh hr hss => ih _ hm hh hr hss
    cases ht with
    | hole => exact hab _ (h.fixed_transfer hrec hs)
    | app hf hx =>
      cases h with
      | app h => exact .app (hrec (Nat.lt_succ_self _) h hf (.cons hx hs))
    | s => exact h.fixed_transfer hrec hs
    | k => exact h.fixed_transfer hrec hs
    | j => exact h.fixed_transfer hrec hs
    | i => exact h.fixed_transfer hrec hs
    | b => exact h.fixed_transfer hrec hs
    | w => exact h.fixed_transfer hrec hs
    | bot => exact h.fixed_transfer hrec hs
    | top => exact h.fixed_transfer hrec hs

theorem HeadLess.contextual {a b : Code} (hab : HeadLess a b) : Less a b := by
  intro c hc
  obtain ⟨k, hk⟩ := hc
  obtain ⟨n, hn⟩ := hk.bounded
  exact ⟨k, hab.transfer n hn (c.replace a b) (Replace.list_refl a b _)⟩

/-- Exact equality of head-success profiles implies contextual equivalence. -/
theorem equiv_of_head {a b : Code} (h : ∀ args, Succeeds a args ↔ Succeeds b args) :
    Equiv a b :=
  ⟨HeadLess.contextual (fun args => (h args).mp),
    HeadLess.contextual (fun args => (h args).mpr)⟩

/-- A fully supplied root S/K computation. -/
inductive RootStep : Code → Code → Prop where
  | s (f g x : Code) : RootStep (.app (.app (.app .s f) g) x)
      (.app (.app f x) (.app g x))
  | k (x y : Code) : RootStep (.app (.app .k x) y) x

theorem RootStep.expand {a b : Code} (hab : RootStep a b)
    {args : List Code} (h : Succeeds b args) : Succeeds a args := by
  cases hab with
  | s => exact .app (.app (.app (.s h)))
  | k => exact .app (.app (.k h))

theorem RootStep.contract {a b : Code} (hab : RootStep a b)
    {n : Nat} {args : List Code} (h : Within n a args) :
    ∃ m, m < n ∧ Within m b args := by
  cases hab with
  | s =>
    cases h with
    | app h =>
      cases h with
      | app h =>
        cases h with
        | app h =>
          cases h with
          | s h => exact ⟨_, by omega, h⟩
  | k =>
    cases h with
    | app h =>
      cases h with
      | app h =>
        cases h with
        | k h => exact ⟨_, by omega, h⟩

theorem RootStep.forward {a b : Code} (hab : RootStep a b) (n : Nat) :
    ∀ {f g args rest}, Within n f args → Replace a b f g →
      List.Forall₂ (Replace a b) args rest → Succeeds g rest := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f g args rest h ht hs
    have hrec : ∀ {m f g xs ys}, m < n → Within m f xs → Replace a b f g →
        List.Forall₂ (Replace a b) xs ys → Succeeds g ys :=
      fun hm hh hr hss => ih _ hm hh hr hss
    cases ht with
    | hole =>
      obtain ⟨m, hm, hh⟩ := hab.contract h
      exact hrec hm hh (.refl a b b) hs
    | app hf hx =>
      cases h with
      | app h => exact .app (hrec (Nat.lt_succ_self _) h hf (.cons hx hs))
    | s => exact h.fixed_transfer hrec hs
    | k => exact h.fixed_transfer hrec hs
    | j => exact h.fixed_transfer hrec hs
    | i => exact h.fixed_transfer hrec hs
    | b => exact h.fixed_transfer hrec hs
    | w => exact h.fixed_transfer hrec hs
    | bot => exact h.fixed_transfer hrec hs
    | top => exact h.fixed_transfer hrec hs

theorem RootStep.backward {a b : Code} (hab : RootStep a b) (n : Nat) :
    ∀ {f g args rest}, Within n f args → Replace b a f g →
      List.Forall₂ (Replace b a) args rest → Succeeds g rest := by
  exact HeadLess.transfer (fun _ h => hab.expand h) n

/-- Root computation preserves the concrete contextual observations both ways. -/
theorem RootStep.equiv {a b : Code} (hab : RootStep a b) : Equiv a b := by
  constructor
  · intro c hc
    obtain ⟨k, hk⟩ := hc
    obtain ⟨n, hn⟩ := hk.bounded
    exact ⟨k, hab.forward n hn (c.replace a b) (Replace.list_refl a b _)⟩
  · intro c hc
    obtain ⟨k, hk⟩ := hc
    obtain ⟨n, hn⟩ := hk.bounded
    exact ⟨k, hab.backward n hn (c.replace b a) (Replace.list_refl b a _)⟩

theorem Equiv.context {t u : Code} (h : Equiv t u) (c : Context) :
    Equiv (c.fill t) (c.fill u) := ⟨h.1.context c, h.2.context c⟩

theorem Equiv.app {f g x y : Code} (hf : Equiv f g) (hx : Equiv x y) :
    Equiv (.app f x) (.app g y) := ⟨hf.1.app hx.1, hf.2.app hx.2⟩

theorem step_equiv {t u : Term} (h : Step t u) : Equiv (.ofTerm t) (.ofTerm u) := by
  induction h with
  | s => exact (RootStep.s _ _ _).equiv
  | k => exact (RootStep.k _ _).equiv
  | app_left _ _ ih => exact ih.app (.refl _)
  | app_right _ _ ih => exact (Equiv.refl _).app ih

theorem reduces_equiv {t u : Term} (h : Reduces t u) : Equiv (.ofTerm t) (.ofTerm u) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (step_equiv h)

end Hstar.Observation
