module

public import Hstar.Quoting
public import Mathlib.Order.FixedPoints

/-!
# The oracle QLESS as a least fixed point

`QLESS {a} {m}` asks whether `a ⊑ m`, where `a` is a pure SKJ term and `m`
may itself call the oracle. An oracle program is represented by an SKJ term
`m` abstracting the oracle, read as `m QLESS`, so both arguments are free
codes of SKJ terms. A table `R` of pairs `(a, m)` is interpreted by its finite
subtables: `oracle F` is a definable join of equality tests, and an oracle
program means the supremum over finite `F ⊆ R` of `m (oracle F)` in the
completed observation order.

The left argument is oracle-free, so the table step is monotone and QLESS is
its least fixed point. The main results:

* `QLESS_eq`: `QLESS {a} {m} = [LESS a m]`, a SEMI verdict of `I` or `BOT`;
* `QLESS_const`: for oracle-free `m = K b` this is `[a ⊑ b]` in H*;
* `QLESS_congr`: QLESS respects H* equality of both arguments;
* `unstratifiedStep_ne`: without stratification no table is consistent, by
  the diagonal program `d = \o. o {d} {BOT}`.

The semantics substitutes finite approximants before evaluating. Showing
that it agrees with an application on the completion is a separate
obligation.
-/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation Observation.Behavior
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.PlotkinFlat (quote eqC eq_quote)
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda

/-- A table of oracle answers: an SKJ term and an SKJ function of the oracle. -/
abbrev Table := Set (Term × Term)

/-! ## Finite oracles -/

/-- `\x y. eqC {a} x (eqC {m} y I)` passes exactly on the codes `{a}` and `{m}`. -/
def atom (p : Term × Term) : Behavior :=
  lam2 (cst eqC ⋆ cst (quote p.1) ⋆ v1 ⋆ (cst eqC ⋆ cst (quote p.2) ⋆ v0 ⋆ cst idB))

theorem atom_quote (p : Term × Term) (a m : Term) :
    app (app (atom p) (quote a)) (quote m) = if (a, m) = p then idB else ⊥ := by
  unfold atom; beta
  change app (app (app eqC (quote p.1)) (quote a))
    (app (app (app eqC (quote p.2)) (quote m)) idB) = _
  rw [eq_quote, eq_quote]
  obtain ⟨b, n⟩ := p
  simp only [Prod.mk.injEq]
  split_ifs <;> subst_vars <;> simp_all [id_app, bot_apply]

/-- The finite oracle answering `I` exactly on the pairs of `F`. -/
def oracle (F : Finset (Term × Term)) : Behavior := F.sup atom

theorem oracle_quote (F : Finset (Term × Term)) (a m : Term) :
    app (app (oracle F) (quote a)) (quote m) = if (a, m) ∈ F then idB else ⊥ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [oracle, bot_apply]
  | insert p F _ ih =>
      rw [oracle, Finset.sup_insert, sup_app, sup_app, atom_quote, ← oracle, ih]
      by_cases hp : (a, m) = p
      · subst hp
        by_cases hF : (a, m) ∈ F <;> simp [hF]
      · simp [hp]

theorem oracle_mono {F G : Finset (Term × Term)} (h : F ⊆ G) : oracle F ≤ oracle G :=
  Finset.sup_mono h

/-! ## Oracle programs -/

/-- Finite subtables. -/
abbrev Sub (R : Table) := {F : Finset (Term × Term) // (↑F : Set (Term × Term)) ⊆ R}

instance (R : Table) : Nonempty (Sub R) := ⟨⟨∅, by simp⟩⟩

/-- The meaning of the oracle program `m` relative to the table `R`. -/
def sem (R : Table) (m : Term) : Completion :=
  ⨆ F : Sub R, Completion.embed (app (Algebra.denote m) (oracle F.1))

theorem sem_mono {R R' : Table} (h : R ⊆ R') (m : Term) : sem R m ≤ sem R' m :=
  iSup_le fun F => le_iSup_of_le (⟨F.1, F.2.trans h⟩ : Sub R') le_rfl

theorem sem_congr (R : Table) {m m' : Term} (h : Algebra.denote m = (Algebra.denote m' : Behavior)) :
    sem R m = sem R m' := by
  simp only [sem, h]

/-- An oracle-free program `K b` means `b`. -/
theorem sem_const (R : Table) (b : Term) : sem R (.app .k b) = Completion.embed (Algebra.denote b) := by
  simp only [sem]
  change ⨆ _ : Sub R, Completion.embed (app (app (Algebra.denote .k) _) _) = _
  simp only [k_apply, iSup_const]

/-- A semiboolean verdict in the completion: `I` if `P` holds, `BOT` otherwise. -/
def verdict (P : Prop) : Completion :=
  open Classical in Completion.embed (if P then idB else ⊥)

theorem embed_bot : Completion.embed ⊥ = ⊥ := le_antisymm (Completion.embed_bot_le ⊥) bot_le

theorem verdict_le_bot (P : Prop) : verdict P ≤ ⊥ ↔ ¬ P := by
  classical
  unfold verdict
  by_cases hP : P
  · simp only [hP, ite_true, not_true_eq_false, iff_false]
    intro h
    rw [← embed_bot, Completion.embed_le_iff, le_bot_iff] at h
    exact idB_ne_bot h
  · simp only [hP, ite_false, not_false_eq_true, embed_bot, le_rfl]

/-- A program that asks the oracle one question means the verdict of the table. -/
theorem sem_of_query (R : Table) {m a b : Term}
    (h : ∀ o, app (Algebra.denote m) o = app (app o (quote a)) (quote b)) :
    sem R m = verdict ((a, b) ∈ R) := by
  classical
  unfold sem verdict
  simp only [h, oracle_quote]
  apply le_antisymm
  · refine iSup_le fun F => ?_
    by_cases hF : (a, b) ∈ F.1
    · simp only [hF, ite_true, F.2 hF, le_rfl]
    · simp only [hF, ite_false, embed_bot, _root_.bot_le]
  · by_cases hR : (a, b) ∈ R
    · refine le_iSup_of_le (⟨{(a, b)}, by simpa using hR⟩ : Sub R) ?_
      simp [hR]
    · simp only [hR, ite_false, embed_bot, _root_.bot_le]

/-! ## The stratified fixed point -/

/-- One round of answers: `(a, m)` passes when `a ⊑ m` relative to `R`. -/
def step : Table →o Table where
  toFun R := {p | Completion.embed (Algebra.denote p.1) ≤ sem R p.2}
  monotone' _ _ h _ hp := hp.trans (sem_mono h _)

/-- The table of QLESS: the least fixed point of `step`. -/
def qlessTable : Table := OrderHom.lfp step

theorem mem_qlessTable (a m : Term) :
    (a, m) ∈ qlessTable ↔ Completion.embed (Algebra.denote a) ≤ sem qlessTable m := by
  conv_lhs => rw [qlessTable, ← OrderHom.map_lfp step]
  rfl

/-- The program `\o. o {a} {m}`. -/
def query (a m : Term) : Term := termOf (lam1 (v0 ⋆ cst (quote a) ⋆ cst (quote m)))

theorem query_apply (a m : Term) (o : Behavior) :
    app (Algebra.denote (query a m)) o = app (app o (quote a)) (quote m) := by
  unfold query; rw [denote_termOf]; beta

/-- The behavior of `QLESS {a} {m}`. -/
def QLESS (a m : Term) : Completion := sem qlessTable (query a m)

/-- Reflection: `QLESS {a} {m} = [LESS a m]`. -/
theorem QLESS_eq (a m : Term) :
    QLESS a m = verdict (Completion.embed (Algebra.denote a) ≤ sem qlessTable m) := by
  rw [QLESS, sem_of_query _ (query_apply a m), mem_qlessTable]

/-- For an oracle-free right side, QLESS decides the H* order. -/
theorem QLESS_const (a b : Term) :
    QLESS a (.app .k b) = verdict ((Algebra.denote a : Behavior) ≤ Algebra.denote b) := by
  rw [QLESS_eq, sem_const, Completion.embed_le_iff]

theorem mem_qlessTable_const (a b : Term) :
    (a, .app .k b) ∈ qlessTable ↔ (Algebra.denote a : Behavior) ≤ Algebra.denote b := by
  rw [mem_qlessTable, sem_const, Completion.embed_le_iff]

/-- Equality of oracle-free terms is decided by two QLESS questions. -/
theorem eq_iff_qless (a b : Term) :
    (Algebra.denote a : Behavior) = Algebra.denote b ↔
      (a, .app .k b) ∈ qlessTable ∧ (b, .app .k a) ∈ qlessTable := by
  rw [mem_qlessTable_const, mem_qlessTable_const]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- QLESS respects H* equality of both arguments. -/
theorem QLESS_congr {a a' m m' : Term} (ha : Algebra.denote a = (Algebra.denote a' : Behavior))
    (hm : Algebra.denote m = (Algebra.denote m' : Behavior)) : QLESS a m = QLESS a' m' := by
  rw [QLESS_eq, QLESS_eq, ha, sem_congr _ hm]

/-- A program may ask its own question; answers nest covariantly. -/
theorem QLESS_query (a b m : Term) :
    QLESS a (query b m) =
      verdict (Completion.embed (Algebra.denote a) ≤ QLESS b m) := by
  rw [QLESS_eq]
  rfl

/-! ## Without stratification there is no consistent table -/

/-- The unstratified step, where both arguments may call the oracle. -/
def unstratifiedStep (R : Table) : Table := {p | sem R p.1 ≤ sem R p.2}

/-- A program that never converges. -/
def botTerm : Term := termOf ⊥

theorem sem_botTerm (R : Table) : sem R botTerm = ⊥ := by
  simp only [sem, botTerm, denote_termOf, bot_apply, embed_bot, iSup_const]

/-- The diagonal program `d = \o. o {d} {BOT}`. -/
def diagonal : Term := Quoting.fixTerm (lam2 (v0 ⋆ v1 ⋆ cst (quote botTerm)))

theorem diagonal_apply (o : Behavior) :
    app (Algebra.denote diagonal) o = app (app o (quote diagonal)) (quote botTerm) := by
  rw [diagonal, Quoting.denote_fixTerm]
  beta

/-- The diagonal program passes exactly when it does not. -/
theorem unstratifiedStep_ne (R : Table) : unstratifiedStep R ≠ R := by
  intro h
  have hd : (diagonal, botTerm) ∈ unstratifiedStep R ↔ (diagonal, botTerm) ∈ R := by rw [h]
  change sem R diagonal ≤ sem R botTerm ↔ _ at hd
  rw [sem_botTerm, sem_of_query R diagonal_apply, verdict_le_bot] at hd
  exact iff_not_self hd.symm

/-- Hence the unstratified step is not monotone. -/
theorem not_monotone_unstratifiedStep : ¬ Monotone unstratifiedStep := fun hm =>
  unstratifiedStep_ne _ (OrderHom.map_lfp ⟨unstratifiedStep, hm⟩)

end Hstar.QLess
