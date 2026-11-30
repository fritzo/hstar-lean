module

public import Hstar.GenericABind
public import Hstar.Head.Exposure

/-! Pure symbolic head replay with a suffix of fresh rigid arguments
corresponds to nominal η expansion. Unused suffix arguments are
separated from the fields of the nominal exposure. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation

def HeadExpr.toNominal : HeadExpr Atom → Expr 0
  | .const c => .code c
  | .var a => .atom a
  | .app f x => .app (toNominal f) (toNominal x)

def etaNames : Nat → Nat → List Nat
  | _, 0 => []
  | next, n + 1 => next :: etaNames (next + 1) n

def etaArgs (next n : Nat) : List (HeadExpr Atom) :=
  (etaNames next n).map (fun a => .var (.rigid a))

def HeadResult.canExpose : HeadResult Atom → Prop
  | .top => True
  | .var a _ => ∀ i, a ≠ .retract i

def HeadResult.agrees (h : Head) (remaining : List (HeadExpr Atom)) : HeadResult Atom → Prop
  | .top => h.atom = none ∧ h.args = []
  | .var a args => h.atom = some a ∧
      args.map HeadExpr.toNominal = h.args ++ remaining.map HeadExpr.toNominal

def EtaReplay (next : Nat) (t : HeadExpr Atom) (args : List (HeadExpr Atom))
    (pad : Nat) (result : HeadResult Atom) : Prop :=
  ∃ (used rest : Nat) (h : Head),
    pad = used + rest ∧ h.binders = etaNames next used ∧
      Exposes next (HeadExpr.toNominal t) (args.map HeadExpr.toNominal) (next + used) h ∧
      HeadResult.agrees h (etaArgs (next + used) rest) result

private theorem eta_replay_prepend (next : Nat) (c : Code) (args : List (HeadExpr Atom))
    (pad : Nat) (result : HeadResult Atom) (short : args.length < arity c)
    (hr : EtaReplay (next + 1) (.const c) (args ++ [.var (.rigid next)]) pad result) :
    EtaReplay next (.const c) args (pad + 1) result := by
  obtain ⟨used, rest, h, hlen, hbinders, he, hagree⟩ := hr
  have hcounter : next + 1 + used = next + (used + 1) := by omega
  refine ⟨used + 1, rest, h.withBinder next, by omega, ?_, ?_, ?_⟩
  · simp only [Head.withBinder, etaNames, hbinders]
  · apply Exposes.etaCode (by simpa only [List.length_map] using short)
    simpa only [List.map_append, List.map_cons, List.map_nil, HeadExpr.toNominal, hcounter] using he
  · rw [hcounter] at hagree
    cases result <;> exact hagree

private theorem replay_saturate (c : Code) (full : List (HeadExpr Atom))
    (hfull : arity c ≤ full.length) (result : HeadResult Atom)
    (saturated : ∀ next args pad, arity c ≤ args.length → full = args ++ etaArgs next pad →
      EtaReplay next (.const c) args pad result)
    (pad next : Nat) (args : List (HeadExpr Atom)) (h : full = args ++ etaArgs next pad) :
    EtaReplay next (.const c) args pad result := by
  induction pad generalizing next args with
  | zero =>
    apply saturated next args 0 ?_ h
    simpa only [h, etaArgs, etaNames, List.map_nil, List.append_nil] using hfull
  | succ pad ih =>
    by_cases henough : arity c ≤ args.length
    · exact saturated next args (pad + 1) henough h
    · apply eta_replay_prepend next c args pad result (Nat.lt_of_not_ge henough)
      refine ih (next + 1) (args ++ [HeadExpr.var (.rigid next)]) ?_
      simpa only [etaArgs, etaNames, List.map_cons, List.append_assoc, List.singleton_append] using h

theorem HeadExposure.eta_replay {t : HeadExpr Atom} {full : List (HeadExpr Atom)}
    {result : HeadResult Atom} (run : HeadExposure t full result) (hgood : HeadResult.canExpose result) :
    ∀ next args pad, full = args ++ etaArgs next pad → EtaReplay next t args pad result := by
  induction run with
  | top full =>
    intro next args pad _
    exact ⟨0, pad, .top, (Nat.zero_add _).symm, rfl, .top, rfl, rfl⟩
  | var a full =>
    intro next args pad he
    refine ⟨0, pad, ⟨[], some a, args.map HeadExpr.toNominal⟩,
      (Nat.zero_add _).symm, rfl, .atom ?_, rfl, ?_⟩
    · intro i hi
      exact (hgood i hi).elim
    · simp only [he, List.map_append, Nat.add_zero]
  | app run ih =>
    intro next args pad he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next (_ :: args) pad (congrArg (_ :: ·) he)
    exact ⟨used, rest, h, hl, hb, .app hr, ha⟩
  | constApp run ih =>
    intro next args pad he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next (.const _ :: args) pad (congrArg (_ :: ·) he)
    exact ⟨used, rest, h, hl, hb, .codeApp hr, ha⟩
  | s run ih =>
    intro next args pad he
    apply replay_saturate .s _ (by simp [arity]) _ ?_ pad next args he
    intro next args pad hlen he
    rcases args with ⟨⟩ | ⟨f, ⟨⟩ | ⟨g, ⟨⟩ | ⟨x, args⟩⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl, he⟩ := he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next args pad he
    exact ⟨used, rest, h, hl, hb, .s hr, ha⟩
  | k run ih =>
    intro next args pad he
    apply replay_saturate .k _ (by simp [arity]) _ ?_ pad next args he
    intro next args pad hlen he
    rcases args with ⟨⟩ | ⟨x, ⟨⟩ | ⟨y, args⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next args pad he
    exact ⟨used, rest, h, hl, hb, .k hr, ha⟩
  | i run ih =>
    intro next args pad he
    apply replay_saturate .ident _ (by simp [arity]) _ ?_ pad next args he
    intro next args pad hlen he
    rcases args with ⟨⟩ | ⟨x, args⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next args pad he
    exact ⟨used, rest, h, hl, hb, .i hr, ha⟩
  | b run ih =>
    intro next args pad he
    apply replay_saturate .compose _ (by simp [arity]) _ ?_ pad next args he
    intro next args pad hlen he
    rcases args with ⟨⟩ | ⟨f, ⟨⟩ | ⟨g, ⟨⟩ | ⟨x, args⟩⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl, he⟩ := he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next args pad he
    exact ⟨used, rest, h, hl, hb, .b hr, ha⟩
  | w run ih =>
    intro next args pad he
    apply replay_saturate .copy _ (by simp [arity]) _ ?_ pad next args he
    intro next args pad hlen he
    rcases args with ⟨⟩ | ⟨f, ⟨⟩ | ⟨x, args⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next args pad he
    exact ⟨used, rest, h, hl, hb, .w hr, ha⟩
  | jLeft run ih =>
    intro next args pad he
    apply replay_saturate .j _ (by simp [arity]) _ ?_ pad next args he
    intro next args pad hlen he
    rcases args with ⟨⟩ | ⟨x, ⟨⟩ | ⟨y, args⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next args pad he
    exact ⟨used, rest, h, hl, hb, .jLeft hr, ha⟩
  | jRight run ih =>
    intro next args pad he
    apply replay_saturate .j _ (by simp [arity]) _ ?_ pad next args he
    intro next args pad hlen he
    rcases args with ⟨⟩ | ⟨x, ⟨⟩ | ⟨y, args⟩⟩ <;> try (simp [arity] at hlen)
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    obtain ⟨used, rest, h, hl, hb, hr, ha⟩ := ih hgood next args pad he
    exact ⟨used, rest, h, hl, hb, .jRight hr, ha⟩

theorem etaNames_length (next n : Nat) : (etaNames next n).length = n := by
  induction n generalizing next with
  | zero => rfl
  | succ n ih => simp only [etaNames, List.length_cons, ih]

theorem etaArgs_length (next n : Nat) : (etaArgs next n).length = n := by
  simp only [etaArgs, List.length_map, etaNames_length]

theorem HeadExposure.balanced_section_spine {next pad a : Nat} {t : HeadExpr Atom}
    {result : HeadResult Atom} (run : HeadExposure t (etaArgs next pad) result)
    (hgood : HeadResult.canExpose result)
    (hbalanced : ∀ last h, Exposes next (HeadExpr.toNominal t) [] last h → h.matches a) :
    ∃ payload fields, result = .var (.sec a) (payload :: fields) ∧ fields.length = pad := by
  obtain ⟨used, rest, h, hp, hb, he, hagree⟩ :=
    HeadExposure.eta_replay run hgood next [] pad rfl
  have hm := hbalanced _ _ he
  have hl : h.binders.length = used := by rw [hb, etaNames_length]
  cases result with
  | top =>
    change h.atom = none ∧ _ at hagree
    have hfalse := hagree.1.symm.trans hm.1
    cases hfalse
  | var label args =>
    change h.atom = some label ∧ _ at hagree
    have hlabel : label = .sec a := Option.some.inj (hagree.1.symm.trans hm.1)
    subst label
    have hlen := congrArg List.length hagree.2
    simp only [List.length_map, List.length_append, etaArgs_length, hm.2, hl] at hlen
    cases args with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons x xs =>
      refine ⟨x, xs, rfl, ?_⟩
      simp only [List.length_cons] at hlen
      omega

theorem HeadExposure.forwarding_spine {next pad a : Nat} {t : HeadExpr Atom}
    {result : HeadResult Atom} (run : HeadExposure t (etaArgs next pad) result)
    (hgood : HeadResult.canExpose result)
    (hforward : ¬ ∃ last, BadForward next (HeadExpr.toNominal t) a last) :
    ∃ fields, result = .var (.rigid a) fields ∧ fields.length = pad := by
  obtain ⟨used, rest, h, hp, hb, he, hagree⟩ :=
    HeadExposure.eta_replay run hgood next [] pad rfl
  have hm : h.atom = some (.rigid a) ∧ h.args.length = h.binders.length := by
    classical
    by_contra hn
    exact hforward ⟨_, .mismatch he (not_and_or.mp hn)⟩
  have hl : h.binders.length = used := by rw [hb, etaNames_length]
  cases result with
  | top =>
    change h.atom = none ∧ _ at hagree
    have hfalse := hagree.1.symm.trans hm.1
    cases hfalse
  | var label args =>
    change h.atom = some label ∧ _ at hagree
    have hlabel : label = .rigid a := Option.some.inj (hagree.1.symm.trans hm.1)
    subst label
    have hlen := congrArg List.length hagree.2
    simp only [List.length_map, List.length_append, etaArgs_length, hm.2, hl] at hlen
    exact ⟨args, rfl, hlen.trans hp.symm⟩

end Hstar.GenericABind
