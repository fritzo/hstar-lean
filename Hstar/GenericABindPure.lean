module

public import Hstar.GenericABind
import Hstar.Solvability
import Mathlib.Data.List.Forall2

/-! The generic-pair machine preserves and reflects SKJ solvability.
The proof reads temporary rigid lambda names as TOP in pure computations. -/

public section

namespace Hstar.GenericABind

open Observation

inductive Projects : Expr 0 → Code → Prop where
  | code (c : Code) : Projects (.code c) c
  | rigid (a : Nat) : Projects (.atom (.rigid a)) .top
  | app {f x c d} : Projects f c → Projects x d → Projects (.app f x) (.app c d)

private theorem projects_pad {args : List (Expr 0)} {cs : List Code}
    (hs : List.Forall₂ Projects args cs) (a : Nat) :
    List.Forall₂ Projects (args ++ [.atom (.rigid a)]) (cs ++ [.top]) := by
  induction hs with
  | nil => exact .cons (.rigid a) .nil
  | cons h _ ih => exact .cons h ih

private theorem pure_probe {next last : Nat} {t : Expr 0} {args : List (Expr 0)} {h : Head}
    (hexp : Exposes next t args last h) :
    ∀ {c cs}, Projects t c → List.Forall₂ Projects args cs → Probe c cs := by
  refine Exposes.rec (motive_1 := fun _ t args _ _ _ =>
    ∀ {c cs}, Projects t c → List.Forall₂ Projects args cs → Probe c cs)
    (motive_2 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hexp
  · intro _ _ c cs hp _
    cases hp
    exact ⟨0, .top _⟩
  · intro _ _ _ _ c cs hp _
    cases hp
    exact ⟨0, .top _⟩
  · intro _ _ _ _ _ _ _ ih c cs hp hs
    cases hp with
    | app hf hx => exact (probe_app _ _ _).mpr (ih hf (.cons hx hs))
  · intro _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    exact (probe_app _ _ _).mpr (ih (.code _) (.cons (.code _) hs))
  · intro _ _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩
    obtain ⟨n, hn⟩ := ih (.app (.app hf hx) (.app hg hx)) hs
    exact ⟨n, .s hn⟩
  · intro _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩
    obtain ⟨n, hn⟩ := ih hx hs
    exact ⟨n, .k hn⟩
  · intro _ _ _ _ _ _ ih c cs hp hs
    cases hp
    rcases hs with ⟨⟩ | ⟨hx, hs⟩
    obtain ⟨n, hn⟩ := ih hx hs
    exact ⟨n, .i hn⟩
  · intro _ _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩
    obtain ⟨n, hn⟩ := ih (.app hf (.app hg hx)) hs
    exact ⟨n, .b hn⟩
  · intro _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hx, hs⟩⟩
    obtain ⟨n, hn⟩ := ih (.app (.app hf hx) hx) hs
    exact ⟨n, .w hn⟩
  · intro _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩
    obtain ⟨n, hn⟩ := ih hx hs
    exact ⟨n, .j_left hn⟩
  · intro _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    rcases hs with ⟨⟩ | ⟨_, ⟨⟩ | ⟨hy, hs⟩⟩
    obtain ⟨n, hn⟩ := ih hy hs
    exact ⟨n, .j_right hn⟩
  · intros; cases ‹Projects _ _›
  · intros; cases ‹Projects _ _›
  · intro _ _ _ _ _ _ _ ih c cs hp hs
    cases hp
    obtain ⟨n, hn⟩ := ih (.code _) (projects_pad hs _)
    exact ⟨n + 1, by simpa only [List.append_assoc, List.singleton_append, List.replicate_succ] using hn⟩
  all_goals
    intros
    first | exact True.intro | cases ‹Projects _ _›


private theorem pad_to_arity (c : Code) (full : List Code) (hfull : arity c ≤ full.length)
    (saturated : ∀ next args cs n, List.Forall₂ Projects args cs →
      arity c ≤ args.length → full = cs ++ List.replicate n .top →
      ∃ last h, Exposes next (.code c) args last h) (n next : Nat)
    {args : List (Expr 0)} {cs : List Code} (hs : List.Forall₂ Projects args cs)
    (he : full = cs ++ List.replicate n .top) :
    ∃ last h, Exposes next (.code c) args last h := by
  induction n generalizing next args cs with
  | zero =>
    apply saturated next args cs 0 hs ?_ he
    simpa only [he, List.replicate_zero, List.append_nil, hs.length_eq] using hfull
  | succ n ih =>
    by_cases henough : arity c ≤ args.length
    · exact saturated next args cs (n + 1) hs henough he
    · obtain ⟨last, h, hr⟩ := ih (next + 1) (projects_pad hs next)
        (by simpa only [List.append_assoc, List.singleton_append, ← List.replicate_succ] using he)
      exact ⟨last, h.withBinder next, .etaCode (Nat.lt_of_not_ge henough) hr⟩

private theorem pure_run {fuel : Nat} {c : Code} {full : List Code}
    (hw : Within fuel c full) :
    ∀ (next : Nat) {t args cs} (n : Nat),
      Projects t c → List.Forall₂ Projects args cs → full = cs ++ List.replicate n .top →
      ∃ last h, Exposes next t args last h := by
  induction hw with
  | top =>
    intro next t args cs n hp _ _
    cases hp
    · exact ⟨next, .top, .top⟩
    · exact ⟨next, _, .atom (by intro i hi; cases hi)⟩
  | app hw ih =>
    intro next t args cs n hp hs he
    cases hp with
    | code =>
      obtain ⟨last, h, hrun⟩ := ih next n (.code _) (.cons (.code _) hs) (congrArg (_ :: ·) he)
      exact ⟨last, h, .codeApp hrun⟩
    | app hf hx =>
      obtain ⟨last, h, hrun⟩ := ih next n hf (.cons hx hs) (congrArg (_ :: ·) he)
      exact ⟨last, h, .app hrun⟩
  | s hw ih =>
    intro next t args cs n hp hs he
    cases hp
    refine pad_to_arity .s _ (by simp [arity]) ?_ n next hs he
    intro next args cs n hs hlen he
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl, he⟩ := he
    obtain ⟨last, h, hrun⟩ := ih next n (.app (.app hf hx) (.app hg hx)) hs he
    exact ⟨last, h, .s hrun⟩
  | k hw ih =>
    intro next t args cs n hp hs he
    cases hp
    refine pad_to_arity .k _ (by simp [arity]) ?_ n next hs he
    intro next args cs n hs hlen he
    rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨last, h, hrun⟩ := ih next n hx hs he
    exact ⟨last, h, .k hrun⟩
  | i hw ih =>
    intro next t args cs n hp hs he
    cases hp
    refine pad_to_arity .ident _ (by simp [arity]) ?_ n next hs he
    intro next args cs n hs hlen he
    rcases hs with ⟨⟩ | ⟨hx, hs⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨last, h, hrun⟩ := ih next n hx hs he
    exact ⟨last, h, .i hrun⟩
  | b hw ih =>
    intro next t args cs n hp hs he
    cases hp
    refine pad_to_arity .compose _ (by simp [arity]) ?_ n next hs he
    intro next args cs n hs hlen he
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl, he⟩ := he
    obtain ⟨last, h, hrun⟩ := ih next n (.app hf (.app hg hx)) hs he
    exact ⟨last, h, .b hrun⟩
  | w hw ih =>
    intro next t args cs n hp hs he
    cases hp
    refine pad_to_arity .copy _ (by simp [arity]) ?_ n next hs he
    intro next args cs n hs hlen he
    rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hx, hs⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨last, h, hrun⟩ := ih next n (.app (.app hf hx) hx) hs he
    exact ⟨last, h, .w hrun⟩
  | j_left hw ih =>
    intro next t args cs n hp hs he
    cases hp
    refine pad_to_arity .j _ (by simp [arity]) ?_ n next hs he
    intro next args cs n hs hlen he
    rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨last, h, hrun⟩ := ih next n hx hs he
    exact ⟨last, h, .jLeft hrun⟩
  | j_right hw ih =>
    intro next t args cs n hp hs he
    cases hp
    refine pad_to_arity .j _ (by simp [arity]) ?_ n next hs he
    intro next args cs n hs hlen he
    rcases hs with ⟨⟩ | ⟨_, ⟨⟩ | ⟨hy, hs⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨last, h, hrun⟩ := ih next n hy hs he
    exact ⟨last, h, .jRight hrun⟩

theorem Projects.converges_iff {t : Expr 0} {c : Code} (h : Projects t c) (next : Nat) :
    Converges next t ↔ Observation.Converges c := by
  constructor
  · rintro ⟨_, _, hexp⟩
    exact (probe_nil _).mp (pure_probe hexp h .nil)
  · rintro ⟨n, hn⟩
    obtain ⟨_, hw⟩ := hn.bounded
    exact pure_run hw next n h .nil rfl

theorem code_converges_iff (c : Code) (next : Nat) :
    Converges next (.code c) ↔ Observation.Converges c :=
  (Projects.code c).converges_iff next

end Hstar.GenericABind

