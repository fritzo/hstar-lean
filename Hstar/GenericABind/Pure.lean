module

public import Hstar.GenericABind
public import Hstar.Solvability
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
    List.Forall₂ Projects (args ++ [.atom (.rigid a)]) (cs ++ [.top]) :=
  List.rel_append hs (.cons (.rigid a) .nil)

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


/-- A flat expression compiled with designated code for its live atoms. -/
inductive FlatCode (atoms : Atom → Code → Prop) : Expr 0 → Code → Prop where
  | code (c : Code) : FlatCode atoms (.code c) c
  | atom {a : Atom} {c : Code} : atoms a c → FlatCode atoms (.atom a) c
  | app {f x c d} : FlatCode atoms f c → FlatCode atoms x d → FlatCode atoms (.app f x) (.app c d)

namespace FlatCode

/-- A successful concrete state includes optional TOP padding. The
corresponding generic state may introduce rigid binders as needed. -/
@[expose] def LiftAt (atoms : Atom → Code → Prop) (fuel : Nat) : Prop :=
  ∀ (next : Nat) (t : Expr 0) (c : Code) (args : List (Expr 0)) (cs : List Code) (pad : Nat),
    FlatCode atoms t c → List.Forall₂ (FlatCode atoms) args cs →
    Within fuel c (cs ++ List.replicate pad .top) → ∃ last h, Exposes next t args last h

/-- The single semantic step needed to lift a concrete evaluation.
SKJ steps and introducing missing arguments are handled by `lift`. -/
@[expose] def AtomLift (atoms : Atom → Code → Prop) : Prop :=
  ∀ fuel, (∀ k, k < fuel → LiftAt atoms k) →
    ∀ (next : Nat) (a : Atom) (c : Code) (args : List (Expr 0)) (cs : List Code) (pad : Nat),
      atoms a c → List.Forall₂ (FlatCode atoms) args cs →
      Within fuel c (cs ++ List.replicate pad .top) → ∃ last h, Exposes next (.atom a) args last h

private theorem pad_to_arity {atoms : Atom → Code → Prop}
    (rigid : ∀ a, atoms (.rigid a) .top) (c : Code) (full : List Code) (hfull : arity c ≤ full.length)
    (saturated : ∀ next args cs n, List.Forall₂ (FlatCode atoms) args cs →
      arity c ≤ args.length → full = cs ++ List.replicate n .top →
      ∃ last h, Exposes next (.code c) args last h) (n next : Nat)
    {args : List (Expr 0)} {cs : List Code} (hs : List.Forall₂ (FlatCode atoms) args cs)
    (he : full = cs ++ List.replicate n .top) :
    ∃ last h, Exposes next (.code c) args last h := by
  induction n generalizing next args cs with
  | zero =>
    apply saturated next args cs 0 hs ?_ he
    simpa only [he, List.replicate_zero, List.append_nil, hs.length_eq] using hfull
  | succ n ih =>
    by_cases henough : arity c ≤ args.length
    · exact saturated next args cs (n + 1) hs henough he
    · obtain ⟨last, h, hr⟩ := ih (next + 1) (List.rel_append hs (.cons (.atom (rigid next)) .nil))
        (by simpa only [List.append_assoc, List.singleton_append, ← List.replicate_succ] using he)
      exact ⟨last, h.withBinder next, .etaCode (Nat.lt_of_not_ge henough) hr⟩

theorem lift {atoms : Atom → Code → Prop} (rigid : ∀ a, atoms (.rigid a) .top)
    (atomStep : AtomLift atoms) (fuel : Nat) : LiftAt atoms fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro next t c args cs n hp hs hw
    cases hp with
    | atom ha => exact atomStep fuel ih next _ _ args cs n ha hs hw
    | app hf hx =>
      cases hw with
      | app h =>
        obtain ⟨last, head, hr⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n hf (.cons hx hs) h
        exact ⟨last, head, .app hr⟩
    | code c =>
      generalize hfull : cs ++ List.replicate n .top = full at hw
      have he := hfull.symm
      clear hfull
      cases hw with
      | top => exact ⟨next, .top, .top⟩
      | app h =>
        obtain ⟨last, head, hr⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n
          (.code _) (.cons (.code _) hs) (by simpa only [he, List.cons_append] using h)
        exact ⟨last, head, .codeApp hr⟩
      | s h =>
        refine pad_to_arity rigid .s _ (by simp [arity]) ?_ n next hs he
        intro next args cs n hs hlen he
        rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n (.app (.app hf hx) (.app hg hx)) hs (by simpa only [he] using h)
        exact ⟨last, h, .s hrun⟩
      | k h =>
        refine pad_to_arity rigid .k _ (by simp [arity]) ?_ n next hs he
        intro next args cs n hs hlen he
        rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n hx hs (by simpa only [he] using h)
        exact ⟨last, h, .k hrun⟩
      | i h =>
        refine pad_to_arity rigid .ident _ (by simp [arity]) ?_ n next hs he
        intro next args cs n hs hlen he
        rcases hs with ⟨⟩ | ⟨hx, hs⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n hx hs (by simpa only [he] using h)
        exact ⟨last, h, .i hrun⟩
      | b h =>
        refine pad_to_arity rigid .compose _ (by simp [arity]) ?_ n next hs he
        intro next args cs n hs hlen he
        rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n (.app hf (.app hg hx)) hs (by simpa only [he] using h)
        exact ⟨last, h, .b hrun⟩
      | w h =>
        refine pad_to_arity rigid .copy _ (by simp [arity]) ?_ n next hs he
        intro next args cs n hs hlen he
        rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hx, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n (.app (.app hf hx) hx) hs (by simpa only [he] using h)
        exact ⟨last, h, .w hrun⟩
      | j_left h =>
        refine pad_to_arity rigid .j _ (by simp [arity]) ?_ n next hs he
        intro next args cs n hs hlen he
        rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n hx hs (by simpa only [he] using h)
        exact ⟨last, h, .jLeft hrun⟩
      | j_right h =>
        refine pad_to_arity rigid .j _ (by simp [arity]) ?_ n next hs he
        intro next args cs n hs hlen he
        rcases hs with ⟨⟩ | ⟨_, ⟨⟩ | ⟨hy, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) next _ _ _ _ n hy hs (by simpa only [he] using h)
        exact ⟨last, h, .jRight hrun⟩


end FlatCode

private def pureAtoms (a : Atom) (c : Code) : Prop :=
  (∃ n, a = .rigid n) ∧ c = .top

private theorem Projects.flatCode {t : Expr 0} {c : Code} (h : Projects t c) :
    FlatCode pureAtoms t c := by
  induction h with
  | code => exact .code _
  | rigid a => exact .atom ⟨⟨a, rfl⟩, rfl⟩
  | app _ _ hf hx => exact .app hf hx

private theorem pure_atom_lift : FlatCode.AtomLift pureAtoms := by
  rintro _ _ next _ _ args _ _ ⟨⟨a, rfl⟩, rfl⟩ _ _
  exact ⟨next, _, .atom (by intro i he; cases he)⟩

theorem Projects.converges_iff {t : Expr 0} {c : Code} (h : Projects t c) (next : Nat) :
    Converges next t ↔ Observation.Converges c := by
  constructor
  · rintro ⟨_, _, hexp⟩
    exact (probe_nil _).mp (pure_probe hexp h .nil)
  · rintro ⟨n, hn⟩
    obtain ⟨_, hw⟩ := hn.bounded
    exact FlatCode.lift (fun a => ⟨⟨a, rfl⟩, rfl⟩) pure_atom_lift _ next t c [] [] n h.flatCode .nil hw

theorem code_converges_iff (c : Code) (next : Nat) :
    Converges next (.code c) ↔ Observation.Converges c :=
  (Projects.code c).converges_iff next

theorem code_head_probe_iff (c : Code) (cs : List Code) (next : Nat) :
    (∃ last h, Exposes next (.code c) (cs.map Expr.code) last h) ↔ Probe c cs := by
  have hs : List.Forall₂ Projects (cs.map Expr.code) cs := by
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact .cons (.code c) ih
  constructor
  · rintro ⟨_, _, he⟩
    exact pure_probe he (.code c) hs
  · rintro ⟨pad, hp⟩
    obtain ⟨fuel, hw⟩ := hp.bounded
    exact FlatCode.lift (fun a => ⟨⟨a, rfl⟩, rfl⟩) pure_atom_lift fuel next _ c _ cs pad
      (.code c) (hs.imp (fun _ _ h => h.flatCode)) hw

end Hstar.GenericABind

