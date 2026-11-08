# Search soundness premises

This records checked progress on the search design in
`../pomagma-private/doc/nn_sat_design.md`. The setting is concrete
`Observation.Behavior`, the contextual observation quotient of finite
S/K/J terms: S, K, and J are the combinators satisfying
`S f g x = f x (g x)`, `K x y = x`, and `J x y = x ⊔ y`.
`⊔` is binary join, `≤` is observational order, `⊥` (BOT) is divergence,
`⊤` (TOP) is the greatest behavior, and I is identity. Application is
`Behavior.app`, written by juxtaposition in the equations below.
Convergence of a behavior means that it differs from `⊥`.

These are semantic contracts for Lean source languages using the existing
verified compiler. They do not prove correspondence with the C++ reducer's
AffineStore representation or certify its implementation of the tests.

## S1: the local test

`Hstar/SearchAdditivity.lean` defines mutually recursive Boolean tests
`LambdaKappa.additive` and `LambdaKappa.additiveIn` on the existing scoped
lambda-join syntax. `lam` is lambda abstraction; `kon` forms a constant
function without extending scope. The test accepts TOP, BOT, constant
functions, additive abstractions, and joins of additive functions.
Accepting BOT also accounts for an empty join.

For an application `f x`, the variable test accepts either

- an additive occurrence in `f`, with `x` free of the tested variable; or
- a variable-free `f` that passes `additive`, with an additive occurrence
  in `x`.

Both parts of a join may contain the tested variable. Arbitrary variable-free
subterms are allowed, without normalization or convergence assumptions.

The checked contracts are:

- `LambdaKappa.preservesJoin_of_additive`: if the test accepts a term `t`,
  its value preserves binary joins at **every** environment.
- `LambdaKappa.denote_sup_of_additiveIn`: if the variable test accepts `t`
  at variable `hole`, interpreting pointwise joined environments equals the
  join of the two interpretations, provided the environments agree away
  from `hole`.
- `LambdaKappa.fill_sup_of_additiveIn`: the corresponding substitution
  equation `t[a ⊔ b] = t[a] ⊔ t[b]` for a one-variable source term.

Here an environment assigns one behavior to each free variable; all copies
of a variable share that assignment. `PreservesJoin f` means
`∀ a b, f (a ⊔ b) = f a ⊔ f b`. The proof is a simultaneous structural
induction, including both tests under binders. The existing
`LambdaKappa.denote_compile` identifies closed-source interpretation with
the compiled finite term.

`JoinContext` also now has `fixed`, `joinBoth`, and `mapExpr` constructors.
`mapExpr` takes an arbitrary expression and a proof that its value preserves
joins in every environment. The existing `JoinContext.eval_sup` and
`JoinContext.aBind_comm` contracts extend to these cases.

## S1.1: scoped occurrences under binders

`Hstar/SearchOccurrences.lean` supplies `LambdaKappa.Occurrence n m`:
a path from a root in scope `n` to an occurrence in scope `m`. Filling the
occurrence uses a source term with **all `m` local variables available**.
In particular, branches need not be closed and may mention variables bound
between the root and the occurrence. Fixed subterms contain no occurrence.

`Occurrence.pathTest` checks the path directly. Function positions, joins,
and binders pass recursively; argument positions require their fixed
function to pass `LambdaKappa.additive`. `Occurrence.AdditiveAt` is the
corresponding semantic premise, and `additiveAt_of_pathTest` proves the
syntactic test sufficient at every environment. Direct induction on the
path proves `prune_join`. `compile_prune_finite` gives the actual compiled
pruning equation for a nonempty finite family. An explicit first branch
records nonemptiness: binary join preservation does not imply that a
constant context sends the empty join to BOT.

`Occurrence.choose_pruning` checks the motivating `λu. (u d | u e)`
equation with `d` and `e` in the local scope of `u`. Here `|` also means
binary join. The proof uses scoped paths directly, rather than encoding a
scoped occurrence as a free variable at the root.

## S2 and S2.1: contracts used by additivity and occurrence tests

`JoinContext.variable_map_sup` proves the environment-relative rule for a
variable head. `Hstar/SearchBindings.lean` supplies a decidable criterion
with finite annotations. `BindingType.any` admits every behavior.
`BindingType.hom domain result` requires both preservation of binary joins
by the function itself and satisfaction of the `result` contract after
application to every value satisfying `domain`. `BindingType.Holds` defines
these contracts. Their sets of values contain BOT and TOP and are closed
under binary joins.

`BindingExpr` carries domain and result annotations on application.
Erasure forgets the annotations and produces ordinary `LambdaKappa`
syntax. `BindingExpr.check` and `BindingExpr.additiveInΓ` now recurse
**mutually**. The symbol `Γ` denotes the contract assigned to each free
variable. In an application, the variable test may pass through the
argument when the function avoids the tested variable and `check` certifies
its annotated function contract. The lambda rule of `check` uses this
context-aware test, with the domain contract added to `Γ`.

The simultaneous proof establishes:

- `check_sound`: checked values satisfy their contracts at every environment
  satisfying `Γ`, including copied variables and higher-order passing.
- `denote_sup_of_additiveInΓ`: accepted variable occurrences preserve joins
  when the two environments agree away from the tested variable and satisfy
  the other variables' contracts.

The second theorem needs **no contract on the tested variable itself**.
A function avoiding that variable has unchanged denotation when the
variable is replaced by TOP, which satisfies every contract. This allows
checking the function at that modified environment. Thus the lambda rule
proves full `PreservesJoin`, even at arguments outside its declared domain;
it does not silently weaken behavior equality to equality on typed inputs.
`typed_eta_checked` certifies `λx. u x` whenever the free `u` has the
appropriate `hom` contract.

`Hstar/TypedSearchOccurrences.lean` combines these contracts with the scoped
path proof. `TypedOccurrence.pathTest` checks each fixed argument head's
contract. `pathTest_sound` supplies `Occurrence.AdditiveAt`, and
`TypedOccurrence.compile_prune_finite` proves the compiled pruning equation.
An unapplied lambda adds `any` to the environment, because equality of
lambda behaviors quantifies over all arguments. An applied lambda's `bind`
path checks its actual argument and adds that argument's certified contract.
A typed variable label alone therefore cannot justify pruning under an
arbitrary, unapplied lambda.

The result contract still matters:
`additive_binding_needs_result_contract` exhibits a join-preserving function
whose partially applied value does not preserve joins. Identity applied to
self-application is the witness.

## A checked choose/cell encoding pattern and its boundary

`Hstar/SearchSudokuPattern.lean` supplies the finite pattern requested by
S2.1. `BindingExpr.selector_checked` generates and certifies every projection
of every positive arity; the example uses all nine possible digit selectors.
Each selector's contract covers every partially applied argument position.
`selector_applyList` proves that selector `i` returns argument `i` after
its full argument vector; `digitTerm_applyList` states this computation
for the actual compiled nine-argument digit terms.
`SearchSudoku.cell_path_checked` accepts the occurrence in

```text
cell peer₁ … peer₈ rest.
```

The eight peer programs are arbitrary fixed expressions, including ones
that mention `cell`. `SearchSudoku.chooseTerm` is explicit finite S/K/J
syntax for `λu. ⋁d∈D u d`, where `D` is a nonempty finite list of digit
selectors and `⋁` is its iterated binary join. `chooseTerm_apply` proves
this exact application equation. `choose_cell_pruning` proves

```text
choose (λcell. cell peer₁ … peer₈ (p | q))
  = choose (λcell. cell peer₁ … peer₈ p)
  | choose (λcell. cell peer₁ … peer₈ q).
```

Both `p` and `q` may refer to the selected cell. Every copy of that variable
and both branch payloads retain the same selected value in each choice
branch. The proof covers arbitrary nonempty finite digit domains, not only
one fixed selector or a single pair of candidates.

**Pomagma encoding obligation.** Either a program encoder must emit the
`BindingType`, `BindingExpr`, and `TypedOccurrence` certificates for its
chosen occurrence, or an inference procedure must produce them. Acceptance
requires that expression erasure and the scoped occurrence filling match
the actual reducer terms and path, and that the checker accepts the
certificates under the declared environment. Every asserted bound-variable
contract must come from a checked actual binding, a proved surrounding
contract, or an unrestricted `any` binder. The projection and peer-feed
annotations and the resulting choice equation are checked here. The exact
`chooseTerm_apply` equation exposes the certified bindings in each choice
branch. Correspondence with Pomagma's concrete encoding, all Sudoku occurrences, or the reverted
inference experiment is not proved.

## S4: additivity beyond comparable pairs

`Behavior.UniversallyAdditive a b` means that **every** behavior `f`
satisfies `f (a ⊔ b) = f a ⊔ f b`.
`universallyAdditive_of_le` proves this for `a ≤ b`.

The incomparable example is now checked:

```text
a = λx. x TOP BOT,     b = λx. x BOT TOP.
```

`topBotPair_botTopPair_incomparable` proves both failures of comparison;
`topBotPair_universallyAdditive` proves the equation for every function.
The general lemma `HeadExpr.eval_top_eq_sup_killed` states that any finite
two-variable program at `(TOP, TOP)` equals the join of its values at
`(TOP, BOT)` and `(BOT, TOP)`. The proof applies
`HeadExpr.bot_of_all_killed` separately to every finite solvability trace.
Thus it proves equality of full behaviors, not just agreement about
convergence without arguments.

By contrast, `identity_pair_additivity_counterexample` checks

```text
a = ⟨I, BOT⟩,  b = ⟨BOT, I⟩,  g z = z K (z F),
g a = BOT,     g b = BOT,       g (a ⊔ b) = I.
```

Here `⟨r,s⟩ = λf. f r s` is a Church pair, and `F = K I` is the second
selector. `twoFieldTest` is the explicit finite compiled witness for `g`.

An exact observation-based characterization is also checked:

```text
¬ UniversallyAdditive a b
  iff ∃ g, g (a ⊔ b) ≠ BOT and g a = BOT and g b = BOT.
```

The theorem is `not_universallyAdditive_iff`; `universallyAdditive_iff`
gives its positive form. The reverse implication from convergence tests to
full equality uses finite solvability traces and a definable continuation
for each trace.

The new common-shape lead is settled for Church pairs in
`Hstar/PairUniversalAdditivity.lean`:

```text
UniversallyAdditive ⟨r,s⟩ ⟨r',s'⟩
  iff ⟨r,s⟩ | ⟨r',s'⟩ = ⟨r | r', s | s'⟩.
```

The theorem is `pair_universallyAdditive_iff`. Necessity tests universal
additivity with the function rebuilding a pair from its two projections.
For sufficiency, observe the collapse equation at the callback
`λr s. g ⟨r,s⟩`, for arbitrary `g`. This retains arbitrary duplication of
the pair by `g`; it is stronger than checking one use of the input.
`pair_no_collapse_iff_mixed_test` connects failed collapse exactly to the
mixed-choice convergence test above.

A structural characterization for arbitrary behaviors beyond a common
Church-pair shape, and its necessary and sufficient uniform-killability
condition, remain open. Uniform killability means one finite number of
BOT arguments kills every value in a class.

## Remaining obligation and review

Pomagma annotation/erasure correspondence remains an external encoding
obligation. S3 remains open: source nondeterministic head reduction needs
an adequacy theorem equating convergence of the compilation with a finite
path to a head normal form. Closed-region refutation and backward propagation should
then follow from that path theorem. The other remaining search question is
S4's stronger structural conjunction characterization, as recorded in
[todo.md](todo.md).

Review commands:

```sh
lake build
lake env leanchecker Hstar.SearchBindings Hstar.SearchOccurrences Hstar.TypedSearchOccurrences Hstar.SearchSudokuPattern Hstar.PairUniversalAdditivity
lake env leanchecker --fresh Hstar.SearchSudokuPattern
lake env leanchecker --fresh Hstar.PairUniversalAdditivity
lake test
```

The two fresh replays also check all imported declarations, including the
changed binding checker and both occurrence modules. The headline statements
and axiom dependencies are pinned in `Test/Headlines.lean`. The proofs use
only Lean's standard `propext`
(propositional extensionality), `Quot.sound` (quotient soundness), and,
where recorded by the pinned audit, `Classical.choice` (choice). Kernel
replay uses Lean's kernel, rather than an implementation-independent verifier.

This checkpoint passed the focused and full builds, `lake test`, ordinary
kernel replay of all five changed proof modules, and fresh replay of both
final modules in the commands above, including the exact compiled digit
computation theorem.
