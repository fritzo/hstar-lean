module

public import Hstar.Oracle.ExtensionalCodes
public import Hstar.Oracle.CompletedConstants

/-!
# NORM and the extensional code operations

`NORM` sends a free code `{t}` to the extensional code `QT [t]` of its
denotation. It is not definable, since it would decide H* equality of
codes, but it is a completed constant: its approximants are the finite
lookup tables `\c. eqC {t} (CODE c) (QT [t])` over finite sets of terms.

On extensional codes, `QAPP_H = NORM o QAPP` and `QUOTE_H = NORM o QUOTE`
compute the extensional comonad operations:

* `QAPP_H_QT`: `QAPP_H (QT f) (QT x) = QT (f x)`;
* `QUOTE_H_QT`: `QUOTE_H (QT x) = QT (QT x)`.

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

/-- `\c. eqC {t} (CODE c) (QT [t])`. -/
def normAtom (t : Term) : Behavior :=
  lam1 (cst eqC ⋆ cst (quote t) ⋆ (cst CODE ⋆ v0) ⋆ cst (QT (Algebra.denote t)))

theorem normAtom_apply (t : Term) (c : Behavior) :
    app (normAtom t) c = app (app (app eqC (quote t)) (app CODE c)) (QT (Algebra.denote t)) := by
  unfold normAtom; beta

theorem normAtom_quote (t u : Term) :
    app (normAtom t) (quote u) = if u = t then QT (Algebra.denote u) else ⊥ := by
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
    app (approx G) (quote u) = if u ∈ G then QT (Algebra.denote u) else ⊥ := by
  classical
  rw [approx_apply]
  simp only [normAtom_quote]
  by_cases h : u ∈ G
  · simp only [h, ite_true]
    refine le_antisymm (Finset.sup_le fun t _ => ?_) ?_
    · split_ifs <;> simp
    · exact le_trans (by simp) (Finset.le_sup (f := fun t => if u = t then QT (Algebra.denote u) else ⊥) h)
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
    meaning (NORM (quote u)) = Completion.embed (QT (Algebra.denote u)) := by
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
theorem NORM_QT (x : Behavior) : meaning (NORM (QT x)) = Completion.embed (QT x) := by
  rw [QT, meaning_NORM_quote, denote_representative]
  rfl

/-- NORM identifies codes of equal behaviors. -/
theorem NORM_congr {u t : Term} (h : (Algebra.denote u : Behavior) = Algebra.denote t) :
    meaning (NORM (quote u)) = meaning (NORM (quote t)) := by
  rw [meaning_NORM_quote, meaning_NORM_quote, h]

/-- `QAPP_H c d = NORM (QAPP c d)`. -/
-- Uppercase with underscore mirrors the Pomagma atom name.
@[nolint defsWithUnderscore]
def QAPP_H (c d : Behavior) : OTerm := NORM (app (app QAPP c) d)

/-- `QUOTE_H c = NORM (QUOTE c)`. -/
-- Uppercase with underscore mirrors the Pomagma atom name.
@[nolint defsWithUnderscore]
def QUOTE_H (c : Behavior) : OTerm := NORM (app QUOTE c)

theorem QAPP_H_QT (f x : Behavior) :
    meaning (QAPP_H (QT f) (QT x)) = Completion.embed (QT (app f x)) := by
  rw [QAPP_H, QT, QT, QAPP_quote, meaning_NORM_quote]
  change Completion.embed (QT (app (Algebra.denote (representative f)) (Algebra.denote (representative x)))) = _
  rw [denote_representative, denote_representative]

theorem QUOTE_H_QT (x : Behavior) :
    meaning (QUOTE_H (QT x)) = Completion.embed (QT (QT x)) := by
  rw [QUOTE_H, QT, QUOTE_quote, meaning_NORM_quote, denote_quoteTerm]

end Hstar.Norm
