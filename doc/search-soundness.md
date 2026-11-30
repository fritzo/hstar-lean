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
The additional `observe` rule below supplies the compositional path through
continuation arguments.

The result contract still matters:
`additive_binding_needs_result_contract` exhibits a join-preserving function
whose partially applied value does not preserve joins. Identity applied to
self-application is the witness.

## S2.3: the actual peer-check shape

The earlier `cell peer₁ … peer₈ rest` example placed `rest` in the wrong
argument position for Pomagma. It has been replaced. The reference is
`pomagma-private/pomagma/examples/search.py`, `_digit_encoding`, lines
39–59, together with `_encode`, lines 78–105. The checked local construction
now follows

```text
caseᵢ = right argᵢ₁ … argᵢ₉,
argᵢⱼ = BOT if i = j, else I,
different left right rest = left case₁ … case₉ rest.
```

Here `rest` is **argument ten**, applied to the selected case. Indices in
Lean use `Fin 9`, with values zero through eight; the subscripts above
label the nine positions. `SearchSudoku.different_digits` proves the exact
execution equation on concrete digit selectors: equal digits return BOT,
and unequal digits return `rest`, without a condition on `rest`.

`caseType = hom any any` is the contract for a function preserving binary
joins. `digitType = arrowsOver 9 caseType caseType` takes nine `caseType`
arguments and returns a `caseType` result. This differs from the older
`arrows 9 caseType`, whose arguments are unrestricted: a projection cannot
promise an additive result when its selected argument is arbitrary.
`selector_checked_over` certifies every projection for every homogeneous
input/output contract. `peerCase_checked` checks each application of
`right` to BOT/I, and `differentHead_checked` checks `left` applied to all
nine such cases. Consequently `differentPath_checked` permits the path
through the final `rest` argument, including a `rest` that is another
peer check. The exact compiled digit computation remains pinned by
`digitTerm_applyList`.

## S2.4: compositional continuation-domain observers

The earlier direct proof through `chooseTerm_apply` did not let
`pathTest` compose through suspended continuation binders. The new
`SearchObservers.lean` supplies this missing contract and rule.

`ObservesOn X f` means that `f` preserves binary joins in its continuation
argument and that `f g = f h` whenever `g x = h x` for every `x` in `X`.
`Observes domain result f` uses the set of values satisfying `domain` for
`X`, and additionally guarantees a `result` value whenever the
continuation maps every `domain` value to a `result` value. These properties
hold for **full behaviors** of the applied observer. They do not assert
equality of the continuation functions outside the certified domain.

`ObserverExpr` is finite syntax for a nonempty join of terms
`λuse. use value`. Its total Boolean checker verifies each value's domain
contract. `ObserverExpr.check_sound` proves the observer contract;
`choose_observes` covers every nonempty finite list of checked values, for
any result contract. Erasure uses the existing finite compiler.

`TypedOccurrence.observe` represents the path into the lambda argument of
such a certified observer. Its `pathTest` checks the body with the bound
variable assigned the observer's domain contract. `pathTest_sound` proves
this sufficient using `Occurrence.observe`: the continuation bodies agree
on the certified domain, observer locality transports that equality, and
observer join preservation distributes the application. Ordinary `lam`
still adds `any`; the stronger rule applies only through a checked
observer. No equality at arguments outside the domain is used.

`SearchSudoku.chooser` certifies arbitrary nonempty finite digit domains;
`chooser_observes` states the contract. `chooseTerm_apply` proves the exact
finite-choice application equation, and `chooser_denote` identifies every
scoped instance with the same closed compiled chooser.

`SearchSudoku.Schedule` composes choices, peer checks, and function-position
applications along a path. A peer may be a previously bound cell or a given
concrete digit. Every schedule, of arbitrary finite depth, passes
`Schedule.path_checked`. `Schedule.compile_prune_finite` obtains the pruning
equation **only from the general `TypedOccurrence.pathTest` theorem**, with
no root-specific unfolding of choices. Its payloads share all variables
bound along the path. `threeCells_path_checked` is a concrete nine-digit,
three-cell instance containing comparisons before and after a nested
continuation binder. The target join is in function position applied to an
arbitrary continuation, matching a chooser occurrence.

## Remaining Pomagma encoding obligation

S2.2 remains: the actual encoder must emit, or inference must produce,
these binding, observer, and scoped-path certificates, and their erasures
must match the reducer terms and the target occurrence. A certificate
label alone supplies no contract. The local chooser/peer constructions and
their arbitrary nested composition are checked here; mapping a complete
Python-generated or C++-stored Sudoku program to those certificates is not
proved. Eager reduction is not assumed to expose any continuation beta
redex in the checked path.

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
`Hstar/Archive/PairUniversalAdditivity.lean`:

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

## Closed head regions and remaining obligations

`LambdaKappa.compile_converges_iff_reachesTop` equates convergence of a
compiled closed term with a finite path in the closed head machine. Its
projection of ordinary head exposures replaces rigid names with TOP.
`ClosedHead.not_reachesTop_of_region` checks region certificates, and
`ClosedHead.not_reachesTop_of_successors` checks backward propagation over
all alternatives. This resolves the closed head region task (S3). See
[the closed convergence proof](reduction-laws.md#rl2-closed-convergence).

Pomagma annotation and erasure correspondence remains an external encoding
obligation. The other open search question is the structural conjunction
characterization (S4). See [the remaining tasks](todo.md).

Review commands:

```sh
lake build
lake env leanchecker Hstar.SearchObservers Hstar.SearchOccurrences Hstar.TypedSearchOccurrences Hstar.Archive.SearchSudokuPattern
lake env leanchecker --fresh Hstar.Archive.SearchSudokuPattern
lake test
```

Fresh replay also checks all imported declarations. The headline statements
and axiom dependencies are pinned in `Test/Headlines.lean`. The proofs use
only Lean's standard `propext` (propositional extensionality), `Quot.sound`
(quotient soundness), and, where recorded by the pinned audit,
`Classical.choice` (choice). Kernel replay uses Lean's kernel, rather than
an implementation-independent verifier.

The focused and full builds, `lake test`, ordinary kernel replay of all
four changed proof modules, and fresh replay of `SearchSudokuPattern`
(including its imported observer and occurrence proofs) passed at this
checkpoint.
