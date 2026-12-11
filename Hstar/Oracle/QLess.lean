module

public import Hstar.Oracle.ExtensionalCodes
public import Hstar.TestingLogic
public import Hstar.Oracle.CompletedConstants
public import Mathlib.Order.FixedPoints

/-!
# The oracle QLESS as a least fixed point

`QLESS {a} {m}` asks whether `a ⊑ m`, where `a` is a pure SKJ term and `m`
may itself call the oracle. An oracle program is represented by an SKJ term
`m` abstracting the oracle, read as `m QLESS`, so both arguments are free
codes of SKJ terms. `OTerm.abs` compiles SKJO terms to such programs.

A table `R` of pairs `(a, m)` is approximated by its finite subtables:
`oracle F` is a definable join of equality tests, guarded by the flat check
`CODE`. These approximants form a directed family, so SKJO terms receive
the completed semantics of `Hstar.Oracle.CompletedConstants`, which is a
precongruence with a context lemma (`le_iff_contextual`).

The left argument is oracle-free, so the table step is monotone and QLESS is
its least fixed point. The main results:

* `QLESS_eq`: `QLESS {a} {m} = [LESS a m]`, a SEMI verdict of `I` or `BOT`;
* `QLESS_const`: for oracle-free `m = K b` this is `[a ⊑ b]` in H*;
* `QLESS_congr`: QLESS respects H* equality of both arguments;
* `QLESS_bot_left`, `QLESS_error_left` and their right-hand versions:
  partial codes fail and ill-formed codes error, as for arithmetic on
  partial numerals;
* `unstratifiedStep_ne`: without stratification no table is consistent, by
  the diagonal program `d = \o. o {d} {BOT}`.
-/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation Observation.Behavior
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.PlotkinFlat (quote eqC eq_quote eq_bot)
open Hstar.Quoting (CODE CODE_quote CODE_bot CODE_idem eq_top)
open Hstar.TestingLogic (IsSemi rawSemi_fixed_iff isSemi_rawSemi)
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda

local notation "TOP" => (Top.top : Behavior)

/-- A table of oracle answers: an SKJ term and an SKJ function of the oracle. -/
abbrev Table := Set (Term × Term)

/-! ## Finite oracles -/

/-- `\x y. eqC {a} (CODE x) (eqC {m} (CODE y) I)` passes exactly on the codes
`{a}` and `{m}`. -/
def preAtom (p : Term × Term) : Behavior :=
  lam2 (cst eqC ⋆ cst (quote p.1) ⋆ (cst CODE ⋆ v1)
    ⋆ (cst eqC ⋆ cst (quote p.2) ⋆ (cst CODE ⋆ v0) ⋆ cst idB))

theorem preAtom_apply (p : Term × Term) (x y : Behavior) :
    app (app (preAtom p) x) y =
      app (app (app eqC (quote p.1)) (app CODE x))
        (app (app (app eqC (quote p.2)) (app CODE y)) idB) := by
  unfold preAtom; beta

/-- `\x y. SEMI (preAtom p x y)`, whose answers are semibooleans. -/
def atom (p : Term × Term) : Behavior := lam2 (cst rawSemi ⋆ (cst (preAtom p) ⋆ v1 ⋆ v0))

theorem atom_apply' (p : Term × Term) (x y : Behavior) :
    app (app (atom p) x) y = app rawSemi (app (app (preAtom p) x) y) := by
  unfold atom; beta

theorem rawSemi_bot : app rawSemi ⊥ = ⊥ := (rawSemi_fixed_iff _).mpr (Or.inl rfl)

theorem rawSemi_idB : app rawSemi idB = idB := (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))

theorem rawSemi_top : app rawSemi TOP = TOP := (rawSemi_fixed_iff _).mpr (Or.inr (Or.inr rfl))

theorem atom_apply (p : Term × Term) (x y : Behavior) :
    app (app (atom p) x) y =
      app rawSemi (app (app (app eqC (quote p.1)) (app CODE x))
        (app (app (app eqC (quote p.2)) (app CODE y)) idB)) := by
  rw [atom_apply', preAtom_apply]

theorem isSemi_atom (p : Term × Term) (x y : Behavior) : IsSemi (app (app (atom p) x) y) := by
  rw [atom_apply']
  exact isSemi_rawSemi _

theorem atom_CODE (p : Term × Term) (x y : Behavior) :
    app (app (atom p) (app CODE x)) (app CODE y) = app (app (atom p) x) y := by
  rw [atom_apply, atom_apply, CODE_idem, CODE_idem]

theorem atom_quote (p : Term × Term) (a m : Term) :
    app (app (atom p) (quote a)) (quote m) = if (a, m) = p then idB else ⊥ := by
  rw [atom_apply, CODE_quote, CODE_quote, eq_quote, eq_quote]
  obtain ⟨b, n⟩ := p
  simp only [Prod.mk.injEq]
  split_ifs <;> subst_vars <;> simp_all [id_app, bot_apply, rawSemi_idB, rawSemi_bot]

theorem atom_bot_left (p : Term × Term) (y : Behavior) : app (app (atom p) ⊥) y = ⊥ := by
  rw [atom_apply, CODE_bot, eq_bot, bot_apply, rawSemi_bot]

theorem atom_error_left (p : Term × Term) {x : Behavior} (hx : app CODE x = TOP) (y : Behavior) :
    app (app (atom p) x) y = TOP := by
  rw [atom_apply, hx, eq_top, top_apply, rawSemi_top]

theorem atom_bot_right (p : Term × Term) (a : Term) : app (app (atom p) (quote a)) ⊥ = ⊥ := by
  rw [atom_apply, CODE_quote, CODE_bot, eq_bot, bot_apply, eq_quote]
  split_ifs <;> simp [id_app, bot_apply, rawSemi_bot]

theorem atom_error_right (p : Term × Term) (a : Term) {y : Behavior} (hy : app CODE y = TOP) :
    app (app (atom p) (quote a)) y = if a = p.1 then TOP else ⊥ := by
  rw [atom_apply, CODE_quote, hy, eq_top, top_apply, eq_quote]
  by_cases h : p.1 = a
  · simp [h, id_app, rawSemi_top]
  · simp [h, Ne.symm h, bot_apply, rawSemi_bot]

/-- The finite oracle: the join of the atoms of `F`. -/
def oracle (F : Finset (Term × Term)) : Behavior := F.sup atom

theorem oracle_apply (F : Finset (Term × Term)) (x y : Behavior) :
    app (app (oracle F) x) y = F.sup fun p => app (app (atom p) x) y := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [oracle, bot_apply]
  | insert p F _ ih => rw [oracle, Finset.sup_insert, sup_app, sup_app, ← oracle, ih,
      Finset.sup_insert]

theorem oracle_quote (F : Finset (Term × Term)) (a m : Term) :
    app (app (oracle F) (quote a)) (quote m) = if (a, m) ∈ F then idB else ⊥ := by
  classical
  rw [oracle_apply]
  simp only [atom_quote]
  by_cases h : (a, m) ∈ F
  · simp only [h, ite_true]
    refine le_antisymm (Finset.sup_le fun p _ => ?_) ?_
    · split_ifs <;> simp
    · exact le_trans (by simp) (Finset.le_sup (f := fun p => if (a, m) = p then idB else ⊥) h)
  · simp only [h, ite_false]
    refine (Finset.sup_eq_bot_iff _ _).mpr fun p hp => ?_
    split_ifs with he
    · exact absurd (he ▸ hp) h
    · rfl

theorem oracle_mono {F G : Finset (Term × Term)} (h : F ⊆ G) : oracle F ≤ oracle G :=
  Finset.sup_mono h

/-! ## The completed oracle -/

/-- Finite subtables. -/
abbrev Sub (R : Table) := {F : Finset (Term × Term) // (↑F : Set (Term × Term)) ⊆ R}

instance (R : Table) : Nonempty (Sub R) := ⟨⟨∅, by simp⟩⟩

/-- The finite approximants of the oracle of `R`. -/
def approx (R : Table) (F : Sub R) : Behavior := oracle F.1

theorem directed_approx (R : Table) : Directed (· ≤ ·) (approx R) := by
  classical
  intro F G
  exact ⟨⟨F.1 ∪ G.1, by simpa using And.intro F.2 G.2⟩,
    oracle_mono Finset.subset_union_left, oracle_mono Finset.subset_union_right⟩

/-- The meaning of an SKJO term when the oracle answers by `R`. -/
abbrev meaning (R : Table) (t : OTerm) : Completion := OTerm.osem (approx R) t

theorem meaning_mono {R R' : Table} (h : R ⊆ R') (t : OTerm) : meaning R t ≤ meaning R' t :=
  iSup_le fun F => le_iSup_of_le (⟨F.1, F.2.trans h⟩ : Sub R') le_rfl

/-- The context lemma for SKJO relative to `R`. -/
theorem le_iff_contextual (R : Table) (t u : OTerm) :
    meaning R t ≤ meaning R u ↔
      ∀ c : OTerm.Ctx, OTerm.Converges (approx R) (c.fill t) →
        OTerm.Converges (approx R) (c.fill u) :=
  OTerm.osem_le_iff_contextual (directed_approx R) t u

/-- The question `QLESS x y` as an SKJO term. -/
def ask (x y : Behavior) : OTerm := .app (.app .oracle (.const x)) (.const y)

theorem meaning_ask (R : Table) (x y : Behavior) :
    meaning R (ask x y) = ⨆ F : Sub R, Completion.embed (app (app (oracle F.1) x) y) := rfl

/-- The meaning of the program `m`, read as `m QLESS`. -/
def sem (R : Table) (m : Term) : Completion := meaning R (.app (.const (Algebra.denote m)) .oracle)

theorem sem_congr (R : Table) {m m' : Term}
    (h : Algebra.denote m = (Algebra.denote m' : Behavior)) : sem R m = sem R m' := by
  simp only [sem, h]

/-- An oracle-free program `K b` means `b`. -/
theorem sem_const (R : Table) (b : Term) :
    sem R (.app .k b) = Completion.embed (Algebra.denote b) := by
  simp only [sem, meaning, OTerm.osem, OTerm.interp]
  change ⨆ _ : Sub R, Completion.embed (app (app (Algebra.denote .k) _) _) = _
  simp only [k_apply, iSup_const]

/-! ## Compiling SKJO terms to programs -/

/-- Bracket abstraction of the oracle. -/
def _root_.Hstar.Observation.OTerm.abs : OTerm → Term
  | .const b => .app .k (termOf b)
  | .oracle => .identity
  | .app f x => .app (.app .s f.abs) x.abs

theorem denote_abs_apply (o : Behavior) (t : OTerm) :
    app (Algebra.denote t.abs) o = OTerm.interp o t := by
  induction t with
  | const b =>
      change app (app (Algebra.denote .k) (Algebra.denote (termOf b))) o = b
      rw [k_apply, denote_termOf]
  | oracle => exact id_app o
  | app f x ihf ihx =>
      change app (app (app (Algebra.denote .s) (Algebra.denote f.abs)) (Algebra.denote x.abs)) o = _
      refine (Algebra.s_apply (D := Behavior) _ _ _).trans ?_
      change app (app (Algebra.denote f.abs) o) (app (Algebra.denote x.abs) o) = _
      rw [ihf, ihx]
      rfl

theorem sem_abs (R : Table) (t : OTerm) : sem R t.abs = meaning R t := by
  simp only [sem, meaning, OTerm.osem, OTerm.interp, denote_abs_apply]

/-! ## Verdicts -/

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

theorem meaning_ask_quote (R : Table) (a m : Term) :
    meaning R (ask (quote a) (quote m)) = verdict ((a, m) ∈ R) := by
  classical
  rw [meaning_ask]
  unfold verdict
  simp only [oracle_quote]
  apply le_antisymm
  · refine iSup_le fun F => ?_
    by_cases hF : (a, m) ∈ F.1
    · simp only [hF, ite_true, F.2 hF, le_rfl]
    · simp only [hF, ite_false, embed_bot, _root_.bot_le]
  · by_cases hR : (a, m) ∈ R
    · refine le_iSup_of_le (⟨{(a, m)}, by simpa using hR⟩ : Sub R) ?_
      simp [hR]
    · simp only [hR, ite_false, embed_bot, _root_.bot_le]

/-- A program that asks the oracle one question means the verdict of the table. -/
theorem sem_of_query (R : Table) {m a b : Term}
    (h : ∀ o, app (Algebra.denote m) o = app (app o (quote a)) (quote b)) :
    sem R m = verdict ((a, b) ∈ R) := by
  rw [← meaning_ask_quote]
  simp only [sem, meaning, OTerm.osem, OTerm.interp, ask, h]

/-! ## The stratified fixed point -/

/-- One round of answers: `(a, m)` passes when `a ⊑ m` relative to `R`. -/
def step : Table →o Table where
  toFun R := {p | Completion.embed (Algebra.denote p.1) ≤ sem R p.2}
  monotone' _ _ h _ hp := hp.trans (meaning_mono h _)

/-- The table of QLESS: the least fixed point of `step`. -/
def qlessTable : Table := OrderHom.lfp step

theorem mem_qlessTable (a m : Term) :
    (a, m) ∈ qlessTable ↔ Completion.embed (Algebra.denote a) ≤ sem qlessTable m := by
  conv_lhs => rw [qlessTable, ← OrderHom.map_lfp step]
  rfl

theorem mem_qlessTable_const (a b : Term) :
    (a, .app .k b) ∈ qlessTable ↔ (Algebra.denote a : Behavior) ≤ Algebra.denote b := by
  rw [mem_qlessTable, sem_const, Completion.embed_le_iff]

/-- QLESS is monotone in the meaning of its right argument, and hence is
preserved by every SKJO context. -/
theorem mem_qlessTable_fill {a : Term} {t u : OTerm}
    (h : meaning qlessTable t ≤ meaning qlessTable u) (c : OTerm.Ctx)
    (ht : (a, (c.fill t).abs) ∈ qlessTable) : (a, (c.fill u).abs) ∈ qlessTable := by
  rw [mem_qlessTable, sem_abs] at ht ⊢
  exact ht.trans (OTerm.osem_fill_le (directed_approx _) h c)

/-! ## QLESS -/

/-- `QLESS x y`, the oracle applied to two arguments. -/
def QLESS (x y : Behavior) : Completion := meaning qlessTable (ask x y)

/-- Reflection: `QLESS {a} {m} = [LESS a m]`. -/
theorem QLESS_eq (a m : Term) :
    QLESS (quote a) (quote m) =
      verdict (Completion.embed (Algebra.denote a) ≤ sem qlessTable m) := by
  rw [QLESS, meaning_ask_quote, mem_qlessTable]

/-- For an oracle-free right side, QLESS decides the H* order. -/
theorem QLESS_const (a b : Term) :
    QLESS (quote a) (quote (.app .k b)) =
      verdict ((Algebra.denote a : Behavior) ≤ Algebra.denote b) := by
  rw [QLESS_eq, sem_const, Completion.embed_le_iff]

/-- Equality of oracle-free terms is decided by two QLESS questions. -/
theorem eq_iff_qless (a b : Term) :
    (Algebra.denote a : Behavior) = Algebra.denote b ↔
      (a, .app .k b) ∈ qlessTable ∧ (b, .app .k a) ∈ qlessTable := by
  rw [mem_qlessTable_const, mem_qlessTable_const]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- QLESS respects H* equality of both arguments. -/
theorem QLESS_congr {a a' m m' : Term} (ha : Algebra.denote a = (Algebra.denote a' : Behavior))
    (hm : Algebra.denote m = (Algebra.denote m' : Behavior)) :
    QLESS (quote a) (quote m) = QLESS (quote a') (quote m') := by
  rw [QLESS_eq, QLESS_eq, ha, sem_congr _ hm]

/-- A program may ask its own question; answers nest covariantly. -/
theorem QLESS_query (a b m : Term) :
    QLESS (quote a) (quote (ask (quote b) (quote m)).abs) =
      verdict (Completion.embed (Algebra.denote a) ≤ QLESS (quote b) (quote m)) := by
  rw [QLESS_eq, sem_abs]
  rfl

/-! ## Partial and ill-formed arguments

Like arithmetic on partial numerals, a partial argument fails and an
ill-formed argument, which `CODE` raises to TOP, errors. -/

theorem QLESS_bot_left (y : Behavior) : QLESS ⊥ y = ⊥ := by
  simp only [QLESS, meaning_ask, oracle_apply, atom_bot_left, Finset.sup_bot, embed_bot,
    iSup_const]

theorem QLESS_bot_right (a : Term) : QLESS (quote a) ⊥ = ⊥ := by
  simp only [QLESS, meaning_ask, oracle_apply, atom_bot_right, Finset.sup_bot, embed_bot,
    iSup_const]

/-- The pair `(a, K a)` lies in the table, so questions about `{a}` are answered. -/
theorem self_mem_qlessTable (a : Term) : (a, .app .k a) ∈ qlessTable :=
  (mem_qlessTable_const a a).mpr le_rfl

theorem meaning_eq_top_of {R : Table} {x y : Behavior} (p : Term × Term) (hp : p ∈ R)
    (h : app (app (atom p) x) y = TOP) : meaning R (ask x y) = Completion.embed TOP := by
  rw [meaning_ask]
  refine le_antisymm (iSup_le fun F => (Completion.embed_le_iff _ _).mpr le_top) ?_
  refine le_iSup_of_le (⟨{p}, by simpa using hp⟩ : Sub R) ?_
  simp [oracle_apply, h]

theorem QLESS_error_left {x : Behavior} (hx : app CODE x = TOP) (y : Behavior) :
    QLESS x y = Completion.embed TOP :=
  meaning_eq_top_of _ (self_mem_qlessTable .k) (atom_error_left _ hx y)

theorem QLESS_error_right (a : Term) {y : Behavior} (hy : app CODE y = TOP) :
    QLESS (quote a) y = Completion.embed TOP :=
  meaning_eq_top_of _ (self_mem_qlessTable a) (by rw [atom_error_right _ a hy]; simp)

theorem QLESS_top_left (y : Behavior) : QLESS TOP y = Completion.embed TOP :=
  QLESS_error_left Quoting.CODE_top y

theorem QLESS_pair_left {a b : Term} (h : a ≠ b) (y : Behavior) :
    QLESS (quote a ⊔ quote b) y = Completion.embed TOP :=
  QLESS_error_left (Quoting.CODE_pair h) y

/-! ## Semiboolean answers and the code check -/

theorem isSemi_sup {u v : Behavior} (hu : IsSemi u) (hv : IsSemi v) : IsSemi (u ⊔ v) := by
  rcases hu with rfl | rfl | rfl
  · simpa using hv
  · rcases hv with rfl | rfl | rfl
    · simp [IsSemi]
    · simp [IsSemi]
    · simp [IsSemi]
  · simp [IsSemi]

theorem isSemi_oracle (F : Finset (Term × Term)) (x y : Behavior) :
    IsSemi (app (app (oracle F) x) y) := by
  rw [oracle_apply]
  induction F using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert p F _ ih => rw [Finset.sup_insert]; exact isSemi_sup (isSemi_atom p x y) ih

/-- QLESS answers are semibooleans: `FIXES SEMI (QLESS x y)`. -/
theorem QLESS_semi (x y : Behavior) :
    meaning qlessTable (.app (.const rawSemi) (ask x y)) = QLESS x y := by
  simp only [QLESS, meaning, OTerm.osem, OTerm.interp, ask]
  congr 1
  funext F
  rw [approx, (rawSemi_fixed_iff _).mpr (isSemi_oracle F.1 x y)]

/-- QLESS sees its arguments only through the code check. -/
theorem QLESS_CODE (x y : Behavior) :
    QLESS x y = meaning qlessTable (ask (app CODE x) (app CODE y)) := by
  simp only [QLESS, meaning_ask, oracle_apply, atom_CODE]

/-! ## QLESS on extensional codes -/

/-- The oracle program `m`, applied to the oracle. -/
def prog (m : Behavior) : OTerm := .app (.const m) .oracle

open Quoting (QUOTE QUOTE_injective denote_representative)

/-- Reflection on extensional codes: `QLESS (QUOTE a) (QUOTE m) = [LESS a (m QLESS)]`. -/
theorem QLESS_QUOTE (a m : Behavior) :
    QLESS (QUOTE a) (QUOTE m) = verdict (Completion.embed a ≤ meaning qlessTable (prog m)) := by
  rw [QUOTE, QUOTE, QLESS_eq, denote_representative]
  simp only [sem, prog, denote_representative]

theorem verdict_le_embed_idB (P : Prop) : verdict P ≤ Completion.embed idB := by
  classical
  unfold verdict
  rw [Completion.embed_le_iff]
  split_ifs
  · exact le_rfl
  · exact _root_.bot_le

theorem QLESS_QUOTE_le (a m : Behavior) : QLESS (QUOTE a) (QUOTE m) ≤ Completion.embed idB := by
  rw [QLESS_QUOTE]
  exact verdict_le_embed_idB _

theorem QLESS_QUOTE_closed (a m : Behavior) : ∃ b, QLESS (QUOTE a) (QUOTE m) = Completion.embed b := by
  rw [QLESS_QUOTE]
  exact ⟨_, rfl⟩

theorem QLESS_QUOTE_bot_right (a : Behavior) : QLESS (QUOTE a) ⊥ = ⊥ := QLESS_bot_right _

theorem QLESS_QUOTE_error_right (a : Behavior) {y : Behavior} (hy : app CODE y = TOP) :
    QLESS (QUOTE a) y = Completion.embed TOP := QLESS_error_right _ hy

theorem QLESS_QUOTE_pair_left {a b : Behavior} (h : a ≠ b) (y : Behavior) :
    QLESS (QUOTE a ⊔ QUOTE b) y = Completion.embed TOP :=
  QLESS_pair_left (fun he => h (QUOTE_injective (congrArg quote he))) y

/-! ## Without stratification there is no consistent table -/

/-- The unstratified step, where both arguments may call the oracle. -/
def unstratifiedStep (R : Table) : Table := {p | sem R p.1 ≤ sem R p.2}

/-- A program that never converges. -/
def botTerm : Term := termOf ⊥

theorem sem_botTerm (R : Table) : sem R botTerm = ⊥ := by
  simp only [sem, meaning, OTerm.osem, OTerm.interp, botTerm, denote_termOf, bot_apply,
    embed_bot, iSup_const]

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
