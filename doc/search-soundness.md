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

## S2: a conservative binding-site criterion

`JoinContext.variable_map_sup` proves the environment-relative rule:
mapping an additive context through a variable preserves joins whenever
that variable's assigned value preserves joins. This premise concerns the
value at that particular application site.

`Hstar/SearchBindings.lean` supplies a decidable sufficient static criterion
with explicit finite annotations. `BindingType.any` admits every behavior.
`BindingType.hom domain result` requires both

1. preservation of binary joins by the function itself; and
2. satisfaction of the `result` contract after application to every value
   satisfying the `domain` contract.

`BindingType.Holds` defines these contracts recursively. Their sets of
values contain BOT and TOP and are closed under binary joins.
`BindingExpr` adds a domain annotation to application; erasure forgets the
annotations and produces ordinary `LambdaKappa` syntax. A raw source term
can always be used with the unrestricted `any` contract. Functions with
stronger contracts must be checked structurally; lambda additivity uses
S1's conservative test.

`BindingExpr.check` is a total Boolean checker. Its main theorem,
`BindingExpr.check_sound`, states that **every** environment satisfying
the variable contracts gives the erased expression its checked result
contract. Application uses both the function's domain/result contract and
the argument's contract. Consequently copies and higher-order passing
retain the guarantee; `checked_result_preservesJoin` and
`checked_variable_argument_sup` give the search equations at such sites.
`check_bind` records the direct lambda-binding rule. The finite checked
example `copiedSelector_contract` passes a two-argument selector through
identity, binds the result, and copies it into both parts of a join.

The result contract matters: `additive_binding_needs_result_contract`
proves that some join-preserving function has a partially applied value
that does not preserve joins. Identity applied to self-application is an
explicit witness. Thus a single Boolean label on a variable cannot by
itself justify every later argument position.

This is checking annotated syntax, not automatic inference of annotations
for an arbitrary program. It does not certify the reverted Pomagma
experiment or claim coverage of its Sudoku examples.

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
for each trace. A structural characterization of those mixed-choice tests
as conjunctions of distinguishing observations, with a necessary and
sufficient uniform-killability criterion, remains open. Uniform killability
means one finite number of BOT arguments kills every value in a class.

## Remaining obligation and review

S3 remains open: source nondeterministic head reduction needs an adequacy
theorem equating convergence of the compilation with a finite path to a
head normal form. Closed-region refutation and backward propagation should
then follow from that path theorem. The other remaining search question is
S4's stronger structural conjunction characterization, as recorded in
[todo.md](todo.md).

Review commands:

```sh
lake build Hstar.SearchAdditivity Hstar.SearchBindings Hstar.UniversalAdditivity Hstar.JoinContexts
lake env leanchecker Hstar.SearchAdditivity
lake env leanchecker Hstar.SearchBindings
lake env leanchecker Hstar.UniversalAdditivity
lake env leanchecker Hstar.JoinContexts
lake env leanchecker --fresh Hstar.SearchAdditivity
lake env leanchecker --fresh Hstar.SearchBindings
lake env leanchecker --fresh Hstar.UniversalAdditivity
lake env leanchecker --fresh Hstar.JoinContexts
lake test
```

The headline statements and axiom dependencies are pinned in
`Test/Headlines.lean`. The focused builds, full build, `lake test`, and
ordinary and fresh kernel replay of all four modules passed. The pinned
proofs use only Lean's standard `propext` (propositional extensionality),
`Quot.sound` (quotient soundness), and, for the context and infinitary
observation arguments, `Classical.choice` (choice). Kernel replay uses
Lean's kernel, rather than an implementation-independent verifier.
