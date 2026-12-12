module

public import Hstar.ConvergenceUndecidable
import Hstar.Oracle.Transfer
public import Hstar.Oracle.QLess
import Hstar.Oracle.QLessInduction

/-!
# Coding a predecessor relation by comparison queries

A single pure function observes every numerical row. To answer the query
at a node, the program supplies its row for each possible child. A row
requires an oracle answer exactly when its index is an actual child.
-/

@[expose] public noncomputable section

namespace Hstar.QLess.Trees

open Observation Observation.Behavior ClosedLambda
open Hstar.PartrecCompiler (num numTerm denote_numTerm encodeTerm primrec_encodeNum recC rec_zero rec_succ
  eq_num compile compile_spec pairC pair_num natCode_val_some num_succ_apply)
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.PlotkinFlat (quote)
open Hstar.Quoting (QAPP QAPP_quote quoteTerm denote_fixTerm fixTerm)

/-- A stream of rows is the join of its first row with the remaining stream. -/
def rowsStep : Behavior := lam3 (cst (Algebra.denote .j) ⋆ (v2 ⋆ v0) ⋆ (v1 ⋆ (cst (Algebra.denote .inr) ⋆ v0)))

theorem rowsStep_apply (f r x : Behavior) :
    app (app (app rowsStep f) r) x = app f x ⊔ app r (inr x) := by
  unfold rowsStep
  simp only [lam3_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  exact j_apply _ _

/-- Enumerate rows indexed by Scott natural numbers, starting at zero. -/
def rows : Behavior := lam1 (cst (Algebra.denote .leastFixedPoint) ⋆ (cst rowsStep ⋆ v0) ⋆ cst (num 0))

theorem rows_apply (f : Behavior) : app rows f = app (fixed (app rowsStep f)) (num 0) := by
  unfold rows
  simp only [lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  change app (app (Algebra.denote .leastFixedPoint) (app rowsStep f)) _ = _
  rw [leastFixedPoint_apply]

theorem mem_traces_unfold_rows (f : Behavior) (args : List Code) (fuel start : Nat) :
    args ∈ (app (unfold (app rowsStep f) fuel) (num start)).traces ↔
      ∃ i, start ≤ i ∧ i < start + fuel ∧ args ∈ (app f (num i)).traces := by
  induction fuel generalizing start with
  | zero => simp only [unfold, bot_apply, traces_bot, Set.mem_empty_iff_false, Nat.add_zero]
            exact ⟨False.elim, fun ⟨_, hle, hlt, _⟩ => (not_lt_of_ge hle hlt).elim⟩
  | succ fuel ih =>
      change args ∈ (app (app (app rowsStep f) (unfold (app rowsStep f) fuel)) (num start)).traces ↔ _
      rw [rowsStep_apply, traces_sup, Set.mem_union, ← show num (start + 1) = inr (num start) from rfl,
        ih]
      constructor
      · rintro (hf | ⟨i, hs, hi, hf⟩)
        · exact ⟨start, le_rfl, by omega, hf⟩
        · exact ⟨i, by omega, by omega, hf⟩
      · rintro ⟨i, hs, hi, hf⟩
        by_cases he : start = i
        · exact Or.inl (he ▸ hf)
        · exact Or.inr ⟨i, by omega, by omega, hf⟩

/-- Every observation of the enumerated function is supplied by one row. -/
theorem mem_traces_rows (f : Behavior) (args : List Code) :
    args ∈ (app rows f).traces ↔ ∃ i, args ∈ (app f (num i)).traces := by
  rw [rows_apply, ← show ofCode .k = num 0 from rfl, mem_traces_app, traces_fixed, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    rw [← mem_traces_app] at hn
    obtain ⟨i, _, _, hi⟩ := (mem_traces_unfold_rows f args n 0).mp hn
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i + 1, ?_⟩
    rw [← mem_traces_app]
    exact (mem_traces_unfold_rows f args (i + 1) 0).mpr ⟨i, Nat.zero_le _, by omega, hi⟩

theorem embed_rows_le (f : Behavior) (z : Completion) : Completion.embed (app rows f) ≤ z ↔
    ∀ i, Completion.embed (app f (num i)) ≤ z := by
  constructor
  · intro h i args hi
    exact h ((mem_traces_rows f args).mpr ⟨i, hi⟩)
  · intro h args ha
    obtain ⟨i, hi⟩ := (mem_traces_rows f args).mp ha
    exact h i hi

/-- Restrict a row to one numeral and attach its oracle verdict. -/
def row : Behavior := lam3 (cst Hstar.PartrecCompiler.eqC ⋆ v2 ⋆ v0 ⋆ v1)

theorem row_apply (n v x : Behavior) : app (app (app row n) v) x =
    app (app (app Hstar.PartrecCompiler.eqC n) x) v := by
  unfold row
  beta

theorem row_num (n i : Nat) (v : Behavior) :
    app (app (app row (num n)) v) (num i) = if n = i then v else ⊥ := by
  rw [row_apply, eq_num]
  split_ifs <;> first | exact id_app _ | exact bot_apply _

def baseRow : Behavior := lam1 (cst row ⋆ v0 ⋆ cst idB)

theorem baseRow_apply (x : Behavior) : app baseRow x = app (app row x) idB := by
  unfold baseRow
  beta

/-- The pure left side of each comparison. -/
def leftSide : Behavior := app rows baseRow

def leftCode : Term := termOf leftSide

def quoteNumeralStep : Behavior := lam2 (cst QAPP ⋆ cst (quote Term.inr) ⋆ v0)

theorem quoteNumeralStep_apply (n v : Behavior) :
    app (app quoteNumeralStep n) v = app (app QAPP (quote Term.inr)) v := by
  unfold quoteNumeralStep
  beta

def quoteNumeral : Behavior := app (app recC (quote .k)) quoteNumeralStep

theorem quoteNumeral_num (n : Nat) : app quoteNumeral (num n) = quote (numTerm n) := by
  induction n with
  | zero => exact rec_zero _ _
  | succ n ih =>
      change app (app (app recC (quote .k)) quoteNumeralStep) (num (n + 1)) = _
      rw [rec_succ]
      change app (app quoteNumeralStep (num n)) (app quoteNumeral (num n)) = _
      rw [ih, quoteNumeralStep_apply, QAPP_quote]
      rfl

open Classical in
/-- A finite program presenting a computable predecessor relation. The
arguments are the parent and possible child, in that order. -/
def ComputesChild (edge : Behavior) (child : Nat → Nat → Prop) : Prop :=
  ∀ n i, app (app edge (num n)) (num i) =
    if child i n then Algebra.denote .k else falseSelector

/-- Given the code of the program family, a node, an oracle, and a row index,
build the row. A nonchild passes unconditionally. -/
def queryRow (edge : Behavior) : Behavior := lam4 (cst row ⋆ v0 ⋆
  ((cst edge ⋆ v2 ⋆ v0) ⋆ (v1 ⋆ cst (quote leftCode) ⋆
    (cst QAPP ⋆ v3 ⋆ (cst quoteNumeral ⋆ v0))) ⋆ cst idB))

theorem queryRow_apply (edge self node o i : Behavior) :
    app (app (app (app (queryRow edge) self) node) o) i = app (app row i)
      (app (app (app (app edge node) i) (app (app o (quote leftCode))
        (app (app QAPP self) (app quoteNumeral i)))) idB) := by
  unfold queryRow
  beta

def programFactory (edge : Behavior) : Behavior := lam3 (cst rows ⋆ (cst (queryRow edge) ⋆ v2 ⋆ v1 ⋆ v0))

theorem programFactory_apply (edge self node o : Behavior) :
    app (app (app (programFactory edge) self) node) o =
      app rows (app (app (app (queryRow edge) self) node) o) := by
  unfold programFactory
  beta

/-- The family of oracle programs given by the recursion theorem. -/
def program (edge : Behavior) (n : Nat) : Term :=
  .app (fixTerm (programFactory edge)) (numTerm n)

def query (edge : Behavior) (n : Nat) : Term × Term := (leftCode, program edge n)

def programRows (edge : Behavior) (n : Nat) (o : Behavior) : Behavior :=
  app (app (app (queryRow edge) (quote (fixTerm (programFactory edge)))) (num n)) o

theorem program_apply (edge : Behavior) (n : Nat) (o : Behavior) :
    app (Algebra.denote (program edge n)) o = app rows (programRows edge n o) := by
  change app (app (Algebra.denote (fixTerm (programFactory edge))) (Algebra.denote (numTerm n))) o = _
  rw [denote_fixTerm, denote_numTerm, programFactory_apply]
  rfl

open Classical in
theorem programRows_apply {edge : Behavior} {child : Nat → Nat → Prop} (he : ComputesChild edge child)
    (F : Finset (Term × Term)) (n i : Nat) :
    app (programRows edge n (oracle F)) (num i) =
      app (app row (num i)) (if child i n ∧ query edge i ∉ F then ⊥ else idB) := by
  classical
  rw [programRows, queryRow_apply, he n i, quoteNumeral_num, QAPP_quote]
  by_cases hc : child i n
  · rw [ite_eq_left hc, k_apply]
    change app (app row (num i)) (app (app (oracle F) (quote leftCode)) (quote (program edge i))) = _
    rw [oracle_quote]
    by_cases hq : query edge i ∈ F <;> simp [hc, query] at hq ⊢
  · rw [ite_eq_right hc, falseSelector_apply]
    simp only [hc, false_and, ite_false]

private theorem nil_mem_identity : [] ∈ idB.traces := by
  apply (Behavior.nil_mem_traces_iff _).mpr
  rw [id_app]
  exact Behavior.nil_mem_traces_top

private theorem numeral_trace_left (i : Nat) :
    [.ofTerm (numTerm i)] ∈ (Algebra.denote leftCode : Behavior).traces := by
  rw [leftCode, denote_termOf, leftSide, mem_traces_rows]
  refine ⟨i, ?_⟩
  rw [baseRow_apply, ← mem_traces_app, ← denote_eq, denote_numTerm, row_num, ite_eq_left rfl]
  exact nil_mem_identity

/-- One round of comparison implements the predecessor rule for every
table, using one finite oracle entry for each required numerical row. -/
theorem query_mem_step_iff {edge : Behavior} {child : Nat → Nat → Prop} (he : ComputesChild edge child)
    (R : Table) (n : Nat) : query edge n ∈ step R ↔ ∀ i, child i n → query edge i ∈ R := by
  classical
  change Completion.embed (Algebra.denote leftCode) ≤ sem R (program edge n) ↔ _
  constructor
  · intro h j hc
    by_contra hn
    obtain ⟨F, hF⟩ := (Completion.mem_iSup _ _).mp (h (numeral_trace_left j))
    change [.ofTerm (numTerm j)] ∈
      (app (Algebra.denote (program edge n)) (oracle F.1)).traces at hF
    rw [program_apply, mem_traces_rows] at hF
    obtain ⟨i, hi⟩ := hF
    rw [programRows_apply he, ← mem_traces_app, ← denote_eq, denote_numTerm, row_num] at hi
    by_cases hij : i = j
    · subst i
      have hh : query edge j ∉ F.1 := fun hm => hn (F.2 hm)
      rw [ite_eq_left rfl, ite_eq_left ⟨hc, hh⟩, traces_bot] at hi
      exact hi
    · rw [ite_eq_right hij, traces_bot] at hi
      exact hi
  · intro h
    rw [leftCode, denote_termOf, leftSide, embed_rows_le]
    intro i
    let F : Sub R := ⟨if child i n then {query edge i} else ∅, by
      by_cases hc : child i n
      · simpa only [hc, ite_true, Finset.coe_singleton, Set.singleton_subset_iff] using h i hc
      · simp [hc]⟩
    have hrow : app (programRows edge n (oracle F.1)) (num i) = app baseRow (num i) := by
      rw [programRows_apply he, baseRow_apply]
      refine congrArg (app (app row (num i))) (ite_eq_right ?_)
      intro ⟨hc, hm⟩
      exact hm (by simp [F, hc])
    rw [← hrow]
    have hs := (embed_rows_le (programRows edge n (oracle F.1))
      (Completion.embed (app rows (programRows edge n (oracle F.1))))).mp le_rfl i
    refine hs.trans ?_
    rw [← program_apply]
    exact OTerm.embed_le_osem (approx R) (.app (.const (Algebra.denote (program edge n))) .oracle) F

/-- Uniform reduction of accessibility to the least comparison table. -/
theorem query_mem_qlessTable_iff {edge : Behavior} {child : Nat → Nat → Prop}
    (he : ComputesChild edge child) (n : Nat) : query edge n ∈ qlessTable ↔ Acc child n :=
  mem_qlessTable_iff_acc child (query edge) (query_mem_step_iff he) n

theorem primrec_query (edge : Behavior) : Primrec fun n =>
    Nat.pair (encodeTerm (query edge n).1) (encodeTerm (query edge n).2) := by
  change Primrec fun n => Nat.pair (encodeTerm leftCode)
    (Nat.pair (encodeTerm (fixTerm (programFactory edge))) (encodeTerm (numTerm n)) + 3)
  exact Primrec₂.natPair.comp (Primrec.const _)
    (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const _) primrec_encodeNum) (Primrec.const 3))

/-- Convert the numeral result of a program on a paired input to a Boolean
selector. Zero is false and a nonzero numeral is true. -/
def compiledEdge (c : Nat.Partrec.Code) : Behavior := lam2 (
  (cst (compile c) ⋆ (cst pairC ⋆ v1 ⋆ v0)) ⋆ cst falseSelector ⋆
    cst (app (Algebra.denote .k) (Algebra.denote .k)))

theorem compiledEdge_apply (c : Nat.Partrec.Code) (n i : Nat) :
    app (app (compiledEdge c) (num n)) (num i) =
      app (app (app (compile c) (num (Nat.pair n i))) falseSelector)
        (app (Algebra.denote .k) (Algebra.denote .k)) := by
  unfold compiledEdge
  simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  change app (app (app (compile c) (app (app pairC (num n)) (num i))) falseSelector) _ = _
  rw [pair_num]

theorem exists_computesChild {edge : Nat → Bool} (h : Computable edge) :
    ∃ c : Behavior, ComputesChild c (fun i n => edge (Nat.pair n i) = true) := by
  let output : Nat → Nat := fun p => bif edge p then 1 else 0
  have hc : Computable output := h.cond (Computable.const 1) (Computable.const 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hc.partrec)
  refine ⟨compiledEdge c, ?_⟩
  intro n i
  rw [compiledEdge_apply, compile_spec, hc]
  change app (app (Hstar.PartrecCompiler.natCode.val (Part.some (output (Nat.pair n i)))) falseSelector) _ = _
  rw [natCode_val_some]
  cases he : edge (Nat.pair n i)
  · simp only [output, he, Bool.false_eq_true, ite_false]
    exact k_apply _ _
  · simp only [output, he, ite_true]
    change app (app (num (0 + 1)) falseSelector) (app (Algebra.denote .k) (Algebra.denote .k)) = _
    rw [num_succ_apply, k_apply]

/-- The index set obtained by numerical coding of the pair of pure terms. -/
def tableIndex : Set Nat := {k | ∃ p ∈ qlessTable, k = Nat.pair (encodeTerm p.1) (encodeTerm p.2)}

theorem tableIndex_pair_iff (a m : Term) : Nat.pair (encodeTerm a) (encodeTerm m) ∈ tableIndex ↔
    (a, m) ∈ qlessTable := by
  constructor
  · rintro ⟨⟨b, p⟩, h, he⟩
    obtain ⟨hb, hp⟩ := Nat.pair_eq_pair.mp he
    obtain rfl := Hstar.PartrecCompiler.encodeTerm_injective hb
    obtain rfl := Hstar.PartrecCompiler.encodeTerm_injective hp
    exact h
  · intro h
    exact ⟨(a, m), h, rfl⟩

/-- A primitive recursive many-one reduction from accessibility in any
computable predecessor relation into the oracle table's index set. -/
theorem accessibility_reduces_to_qlessTable {edge : Nat → Bool} (h : Computable edge) :
    ∃ f : Nat → Nat, Primrec f ∧ ∀ n,
      f n ∈ tableIndex ↔ Acc (fun i n => edge (Nat.pair n i) = true) n := by
  obtain ⟨c, hc⟩ := exists_computesChild h
  refine ⟨_, primrec_query c, fun n => ?_⟩
  rw [← query_mem_qlessTable_iff hc]
  constructor
  · rintro ⟨⟨a, m⟩, hm, he⟩
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp he
    have hq : query c n = (a, m) :=
      Prod.ext (Hstar.PartrecCompiler.encodeTerm_injective h1) (Hstar.PartrecCompiler.encodeTerm_injective h2)
    rwa [hq]
  · intro hn
    exact ⟨query c n, hn, rfl⟩

end Hstar.QLess.Trees
