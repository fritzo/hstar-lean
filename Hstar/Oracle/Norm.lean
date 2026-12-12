module

public import Hstar.Oracle.ExtensionalCodes
public import Hstar.Oracle.CompletedConstants

/-!
# NORM and the extensional code operations

`NORM` sends a free code `{t}` to the extensional code `QUOTE [t]` of its
denotation. A pure definition would decide H* equality of codes.
`JointOracle.meaning_normFromQLess` realizes it using comparison alone.
`JointOracle.not_norm_idempotent` shows why its retraction law requires
a restriction to syntax codes. Its approximants are the finite
lookup tables `\c. eqC {t} (CODE c) (QUOTE [t])` over finite sets of terms.

On extensional codes, `QAPP_H = NORM o QAPP` and `QUOTE_H = NORM o QQUOTE`
compute the extensional comonad operations:

* `QAPP_H_QUOTE`: `QAPP_H (QUOTE f) (QUOTE x) = QUOTE (f x)`;
* `QUOTE_H_QUOTE`: `QUOTE_H (QUOTE x) = QUOTE (QUOTE x)`.

This module treats `NORM` as a standalone constant. `Hstar.JointOracle`
combines its approximants with those of the comparison oracle `QLESS`.
-/

@[expose] public noncomputable section

namespace Hstar.Norm

open Observation Observation.Behavior
open Hstar.Plotkin (idB id_app)
open Hstar.PlotkinFlat
open Hstar.ClosedLambda
open Hstar.Quoting

/-- `\c. eqC {t} (CODE c) (QUOTE [t])`. -/
def normAtom (t : Term) : Behavior :=
  lam1 (cst eqC ⋆ cst (quote t) ⋆ (cst CODE ⋆ v0) ⋆ cst (QUOTE (Algebra.denote t)))

theorem normAtom_apply (t : Term) (c : Behavior) :
    app (normAtom t) c = app (app (app eqC (quote t)) (app CODE c)) (QUOTE (Algebra.denote t)) := by
  unfold normAtom; beta

theorem normAtom_quote (t u : Term) :
    app (normAtom t) (quote u) = if u = t then QUOTE (Algebra.denote u) else ⊥ := by
  rw [normAtom_apply, CODE_quote, eq_quote]
  by_cases h : u = t
  · subst h
    simp [id_app]
  · simp [h, Ne.symm h, bot_apply]

/-- The finite lookup table for the terms in `G`. -/
def approx (G : Finset Term) : Behavior := G.sup normAtom

theorem approx_apply (G : Finset Term) (c : Behavior) :
    app (approx G) c = G.sup fun t => app (normAtom t) c := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [approx, bot_apply]
  | insert t G _ ih => rw [approx, Finset.sup_insert, sup_app, ← approx, ih, Finset.sup_insert]

theorem approx_quote (G : Finset Term) (u : Term) :
    app (approx G) (quote u) = if u ∈ G then QUOTE (Algebra.denote u) else ⊥ := by
  classical
  rw [approx_apply]
  simp only [normAtom_quote]
  by_cases h : u ∈ G
  · simp only [h, ite_true]
    refine le_antisymm (Finset.sup_le fun t _ => ?_) ?_
    · split_ifs <;> simp
    · exact le_trans (by simp) (Finset.le_sup (f := fun t => if u = t then QUOTE (Algebra.denote u) else ⊥) h)
  · simp only [h, ite_false]
    refine (Finset.sup_eq_bot_iff _ _).mpr fun t ht => ?_
    split_ifs with he
    · exact absurd (he ▸ ht) h
    · rfl

theorem approx_bot (G : Finset Term) : app (approx G) ⊥ = ⊥ := by
  rw [approx_apply]
  apply (Finset.sup_eq_bot_iff _ _).mpr
  intro t _
  rw [normAtom_apply, CODE_bot, eq_bot, bot_apply]

theorem approx_mono {G H : Finset Term} (h : G ⊆ H) : approx G ≤ approx H := Finset.sup_mono h

theorem directed_approx : Directed (· ≤ ·) approx := by
  classical
  intro G H
  exact ⟨G ∪ H, approx_mono Finset.subset_union_left, approx_mono Finset.subset_union_right⟩

/-- The meaning of a term over `NORM`. -/
abbrev meaning (t : OTerm) : Completion := OTerm.osem approx t

/-- `NORM x` as a term. -/
def NORM (x : Behavior) : OTerm := .app .oracle (.const x)

theorem meaning_NORM_bot : meaning (NORM ⊥) = Completion.embed ⊥ := by
  simp only [NORM, OTerm.osem, OTerm.interp, approx_bot, iSup_const]

theorem meaning_NORM_quote (u : Term) :
    meaning (NORM (quote u)) = Completion.embed (QUOTE (Algebra.denote u)) := by
  classical
  apply le_antisymm
  · refine iSup_le fun G => ?_
    change Completion.embed (app (approx G) (quote u)) ≤ _
    rw [approx_quote]
    split_ifs
    · exact le_rfl
    · exact Completion.embed_bot_le _
  · refine le_trans ?_ (OTerm.embed_le_osem approx (NORM (quote u)) {u})
    change Completion.embed _ ≤ Completion.embed (app (approx {u}) (quote u))
    rw [approx_quote, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_singleton_self u))]

/-- NORM fixes extensional codes. -/
theorem NORM_QUOTE (x : Behavior) : meaning (NORM (QUOTE x)) = Completion.embed (QUOTE x) := by
  rw [QUOTE, meaning_NORM_quote, denote_representative]
  rfl

/-- NORM identifies codes of equal behaviors. -/
theorem NORM_congr {u t : Term} (h : (Algebra.denote u : Behavior) = Algebra.denote t) :
    meaning (NORM (quote u)) = meaning (NORM (quote t)) := by
  rw [meaning_NORM_quote, meaning_NORM_quote, h]

/-- `QAPP_H c d = NORM (QAPP c d)`. -/
-- Uppercase with underscore mirrors the Pomagma atom name.
@[nolint defsWithUnderscore]
def QAPP_H (c d : Behavior) : OTerm := NORM (app (app QAPP c) d)

/-- `QUOTE_H c = NORM (QQUOTE c)`. -/
-- Uppercase with underscore mirrors the Pomagma atom name.
@[nolint defsWithUnderscore]
def QUOTE_H (c : Behavior) : OTerm := NORM (app QQUOTE c)

theorem QAPP_H_QUOTE (f x : Behavior) :
    meaning (QAPP_H (QUOTE f) (QUOTE x)) = Completion.embed (QUOTE (app f x)) := by
  rw [QAPP_H, QUOTE, QUOTE, QAPP_quote, meaning_NORM_quote]
  change Completion.embed (QUOTE (app (Algebra.denote (representative f)) (Algebra.denote (representative x)))) = _
  rw [denote_representative, denote_representative]

theorem QUOTE_H_QUOTE (x : Behavior) :
    meaning (QUOTE_H (QUOTE x)) = Completion.embed (QUOTE (QUOTE x)) := by
  rw [QUOTE_H, QUOTE, QQUOTE_quote, meaning_NORM_quote, denote_quoteTerm]

end Hstar.Norm
