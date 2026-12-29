# Shallow second-order arithmetic with one unary predicate

One unary predicate, zero syntax tags, and 29 Horn clauses (18 with at most
two free variables and 11 closed facts) interpret full second-order arithmetic
directly over `Completion` using only existing monotone SKJA combinators and
eight composition equations. Unlike the syntax-encoded calculus in
[open-basis.md](open-basis.md), numbers are native Scott numerals, sets are
arbitrary completed elements via `Kernel.extent`, atomic formulas are native
order comparisons, and proved arithmetic identities export directly to guarded
combinator equations without an auxiliary export predicate.

[Generated data](generated-data.md) gives a parametric alternative.
It interprets these operations by folds and recovers membership and
guarded comparisons from a single enumeration.

The flagship results are `Hstar.Power.shallow_translation`,
`Hstar.Power.shallow_sound`, `Hstar.Power.shallow_export_eq`, and
`Hstar.Power.shallow_export_eq_completion` in
[ShallowArithmetic.lean](../Hstar/Oracle/ShallowArithmetic.lean), backed by
the soundness model `Shallow.Basis.checked` in
[ShallowLogic.lean](../Hstar/Oracle/ShallowLogic.lean), the continuity
obstructions in [InternalAdjoints.lean](../Hstar/Oracle/InternalAdjoints.lean),
the native combinator canaries in
[ShallowCanaries.lean](../Hstar/Oracle/ShallowCanaries.lean), and the
compressed two-level algebra in
[ShallowAlgebra.lean](../Hstar/Oracle/ShallowAlgebra.lean).

## Why a Horn-level predicate is necessary

Pure SKJA combinators admit exact finite right adjoints for join-preserving
binders with continuous `{BOT, TOP}` failure tests, but Scott continuity blocks
pure combinatory right adjoints and extensional universal quantifiers beyond
that boundary.

[InternalAdjoints.lean](../Hstar/Oracle/InternalAdjoints.lean) extends
[BinderResidual.lean](../Hstar/Oracle/BinderResidual.lean) and proves four
sharp boundary theorems:

- `Kernel.invariant_residual` and `Kernel.invariant_section`: the invariant
  join `invBinder f q = ⋁ { q (H y) y | f y ≤ y }` has the finite pure-SKJA
  right adjoint `ceiling (mask (V f)) z`, even though `invBinder` is antitone
  in `f` (`Kernel.no_uniform_invBinder`).
- `Kernel.no_div_right_adjoint`: `DIV ∘ _` has no continuous right adjoint in
  `Completion`.
- `Kernel.no_search_right_adjoint`: `Orbit.search s` (`V (C B s)`) has no
  continuous right adjoint in general, witnessed by `collapseNat`.
- `Kernel.no_two_sign_forall`: even when every numerical predicate is supplied
  with both its positive and negative `Classifies` tables
  `⟨tableOf Q, tableOf (¬ Q)⟩`, no completed combinator decides `∀ n`.

## Tag-free formula representation over eight equations

Three combinatory constructors built solely from `K`, `PAIR`, `S`, `B`, `C`,
and `I` are mutually disjoint and injective across all of `Completion`,
eliminating syntax tags and well-formedness guards.

Write `∘` for composition, `f * g` for `S f g`, `hd = CI K`, `tl = CI (K I)`,
`[x, y] = (PAIR ∘ x) * y`, and `U f = C ((B f) ∘ PAIR)`. The eight equations in
`Shallow.Basis` are left/right identity for `∘`, associativity of `∘`,
distribution of `*` over `∘`, constant composition `K x ∘ y = K x`, pair
projections `hd ∘ [x, y] = x` and `tl ∘ [x, y] = y`, and binder shifting
`U x ∘ y = U (x ∘ [hd, y ∘ tl])`, together with reflexivity of `≤`.

```text
atom p q  =  K ∘ [p, q]           -- holds at e iff  p e ≤ q e
imp φ ψ   =  [φ, ψ]               -- holds at e iff  φ(e) → ψ(e)
all φ     =  K ∘ (K ∘ U φ)        -- holds at e iff  ∀ x, φ ⟨x, e⟩
```

Because `K ⟨p, q⟩`, `⟨a, b⟩`, and `K (K f)` are pairwise disjoint and
injective on `Completion`, the strictly positive inductive relation `Decodes`
assigns a unique proposition to every decodable value (`Decodes.unique`).
Truth of an open formula is non-vacuous decoding:

```text
Valid φ  :=  ∀ e, ∃ P, Decodes (φ e) P ∧ P.
```

Well-formedness needs no second predicate: `Form φ := Valid [φ, φ]` holds
exactly when `φ e` decodes at every `e` (`Shallow.Basis.form_iff`).

## Rules, bidirectional bridges, and comprehension

All 18 parameterized rules in `Shallow.Basis.Closed` have at most two free
variables, and the remaining 11 axioms are closed 0-variable facts.

- **Exact bidirectional order bridge:** `order_in` and `order_out` identify
  atomic validity with native Scott order (`Valid (atom p q) ↔ p ≤ q`).
  `nat_in` and `nat_out` identify universally quantified numerical comparisons
  with `natGuard` order (`Valid (allN (atom (p ∘ hd) (q ∘ hd))) ↔ G p ≤ G q`).
  Set-level quantification over `L = G ∘ (B DIV)` transfers directly via
  derived `set_export` and `set_import` with zero extra rules.
- **Native numbers and sets:** `isNum a` abbreviates
  `natCast ∘ a ≤ a ∧ natTest ∘ a = K I`, characterizing Scott numerals in
  `Completion` (`ZeroCut.number_iff`). Membership `mem a x` is `S x a ≤ K BOT`
  (`x e (a e) = BOT`), so every completed element already names its extent
  without a set well-formedness predicate.
- **One-variable impredicative comprehension:** `comprehension` takes one free
  formula variable `φ` and asserts
  `∃ x, ∀ n, isNum n → (x n = BOT ↔ φ(n, e))`, validated in `Completion` by
  `Kernel.reprSet {n | P (num n)}`. Set induction (`set_induct`) and the ten
  Peano arithmetic laws for `0`, `INR`, `addC`, and `mulC` are closed
  0-variable facts.

## Interpretation of full second-order arithmetic and direct export

`Hstar.Power.shallow_translation` compiles every finite derivation in
`Hstar.Power.Deriv .full` into any `Shallow.Basis.Closed` predicate, and
`Hstar.Power.shallow_sound` recovers standard semantic truth on closed
sentences.

Because numerical terms translate directly to executable SKJ combinators
(`Shallow.prog`), any `Deriv .full` proof of `∀ n, a(n) = c(n)` exports
directly via `nat_out` to guarded combinator equality (`shallow_export_eq`,
`shallow_export_eq_completion`, instantiated by `shallow_export_add_zero`)
without passing through `OpenBasis` or a second unary predicate.

## Native combinator canaries

[ShallowCanaries.lean](../Hstar/Oracle/ShallowCanaries.lean) exercises the
shallow calculus directly on recursive SKJ combinators without `OpenBasis`,
without any second predicate, and without any extra export rules:

- **Derived formula induction (`formula_induct_ctx`, `formula_induct`):**
  Combines 1-variable `comprehension` with 0-variable `set_induct` inside
  `Shallow.Basis.Closed` to derive induction for any open formula under an
  arbitrary ambient hypothesis.
- **Ackermann totality and guarded export (`ack_total`, `ack_row_export`,
  `ackFix_op_valid`, `ackFix_row_guard`, `ackFix_total_from_shallow`):**
  Validates only the three 1-step operational unfolding equations of the pure
  SKJ combinator `Restricted.ackFix` (zero `Acc` induction), derives nested
  totality purely inside `Shallow.Basis.Closed`, and exports each row directly
  via `nat_out` to `G (natTest ∘ ackRow m) = G (K I)`.
- **Unbounded search termination (`search_export`, `total_range_id`,
  `ackFix_search_terminates`):** Exports any `∀ n, ∃ m, f n = g m` derivation
  directly to `G (natRangeCheck f g) = G (K I)` for unbounded Scott-closure
  search `Orbit.search INR` using only `nat_out` and `leibniz`, instantiated
  on every row of `Restricted.ackFix`.

## Two-level compressed algebra

[ShallowAlgebra.lean](../Hstar/Oracle/ShallowAlgebra.lean) compresses everyday
proofs into a Hilbert-free positive layer conservatively derivable from
`Shallow.Basis.Closed`:

- **Single-atom pair-order conjunction (`pair_le_iff`, `valid_atom_push`):**
  Pair-order monotonicity collapses finite conjunctions of order comparisons
  into a single `atom`: `eqP a c = atom [a, c] [c, a]` replaces four nested
  implications and two falsums (`valid_eqP_iff`), and
  `isNumP a = atom [natCast ∘ a, [natTest ∘ a, K I]] [a, [K I, natTest ∘ a]]`
  replaces nine nested implications and six falsums. Zero-kernel conjunction
  (`JOIN`) and implication (`DIV ∘ p` via `LESS` and `COMP`) bridge directly
  to `Valid (mem _ _)` with zero `imp` constructors (`valid_mem_and`,
  `valid_mem_imp`, `valid_mem_imp2`).
- **Positive structural and induction layer (`Basis.Compressed`):** Replaces
  Hilbert `k_ax`/`s_ax`/`dne` and comprehension-based induction with direct
  cut, swap, `S`, weakening, quantified induction (`nat_induct`, `ctx_induct`),
  and `leibniz_isNumP`, eliminating `Form` premises wherever `Valid` premises
  already imply decoding. Proved conservatively derivable from
  `Shallow.Basis.Closed` plus three 2-variable pair-order laws (`PairOrder`)
  and three well-formedness inversions (`WellFormedInv`) in
  `Basis.Compressed.ofClosed`, hence sound in `Completion`
  (`Compressed.checked`) while retaining full $Z_2$ strength.
- **Compressed Ackermann totality (`ack_total_p`, `ack_row_export_p`,
  `ackFix_opP_valid`, `ackFix_row_guard_p`, `ackFix_total_from_compressed`):**
  Reproves Ackermann totality and guarded `natGuard` export purely in
  `Basis.Compressed` using only `atom`, `imp`, and `allNP` (zero `neg`,
  `fls`, `conj`, or `comprehension`).

## Scope and next steps

This establishes a shallow, tag-free, one-predicate $Z_2$ calculus with direct
bidirectional `LESS` and `natGuard` bridges, a conservatively derived
Hilbert-free two-level algebra, and verified end-to-end recursive combinator
exports. Further reducing formula nesting depth and term rarity for bottom-up
saturation remains the next engineering target.

## Verification

```sh
lake build Hstar.Oracle.InternalAdjoints Hstar.Oracle.ShallowLogic Hstar.Oracle.ShallowArithmetic Hstar.Oracle.ShallowCanaries Hstar.Oracle.ShallowAlgebra
lake env leanchecker Hstar.Oracle.InternalAdjoints
lake env leanchecker Hstar.Oracle.ShallowLogic
lake env leanchecker Hstar.Oracle.ShallowArithmetic
lake env leanchecker Hstar.Oracle.ShallowCanaries
lake env leanchecker Hstar.Oracle.ShallowAlgebra
lake test
```
