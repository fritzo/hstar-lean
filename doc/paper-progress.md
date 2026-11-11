# Definable Data Types as Lattices proof audit

This note records the obligations from the paper's review boxes. All
theorems below concern the concrete contextual order on closed SKJ
behaviors. None extends application to the observation completion. The
implementation of A used by the casts still denotes the specified
completed admissible-pair supremum.

## P1 · Pure range property

`Hstar.Observation.pure_range_singleton_or_infinite` proves both input
variants. For a finite term F made of S, K, and application, either
`F x = F y` for all behaviors x and y, or there is an injective sequence
`n ↦ F Mₙ` with every Mₙ closed and pure. In particular the infinite
alternative is witnessed by pure inputs even when tests admit SKJ.

Take symbolic finite readbacks of the open program `F x`. If all omit x,
`eval_eq_of_readbacks_avoid` uses finite demands to transfer successful
observations between arbitrary substitutions. If one mentions x,
`bohm_out_of_readback` follows a path to a head occurrence of x. Each
other variable is supplied a Church tuple operator of one shared width
that exceeds the argument counts along the path. A fixed stack of
projections extracts `x` applied to k arguments. Their values can depend
on x, but their number k is fixed. Substitution of the pure term
`K^(k+n) I` gives the distinguishable observations `K^n I`.

This formalizes the Böhm-out approach to the range property in the
concrete calculus. Barendregt attributes the result for models satisfying
Böhm-tree equality to Wadsworth in Proposition 2.3 of his 2008 paper.
Polonsky's counterexample concerns the smaller pure theory H.
[Barendregt (2008)](https://ftp.cs.ru.nl/CSI/CompMath.Found/Range.pdf),
[Polonsky (2012)](https://doi.org/10.2178/jsl.7704080)

## P2 · Uniform polynomial inhabitants

Write `Tσ = Polynomial.raw arity` for `arity : Fin m → Nat`.

- `Polynomial.raw_fixed_context_density` proves P2(a). At a nontop fixed
  point, one finite join of actual constructors below the point witnesses
  each successful context, including a context that duplicates its input.
- `Polynomial.raw_nullary_fixed_iff` proves P2(b). The constructors below
  a proper point determine a set of tags whose join is the point. A handler
  vector with top at one tag and bottom elsewhere distinguishes every
  two tag sets. All-bottom handlers distinguish their joins from top.
  `Polynomial.nullaryInhabitants_card` checks the count `2^m + 1`,
  including m = 0, with `nullaryInhabitantsEquiv` giving the bijection.
- `Polynomial.denote_exactTerm` identifies the finite cast with
  `P Tσ dσ`, where `Polynomial.disambiguatorTerm arity` compiles dσ.
  `Polynomial.exact_fixed_iff` and `exact_fixed_bot_iff` prove P2(c).
  A singleton signature reconstructs its constructor by applying field
  selectors, including at bottom. For several tags, each handler
  reconstructs its fields and probes the input for a different tag. Two
  tags force top. If only one tag occurs, all constructor observations
  are bounded by its reconstruction. For the empty signature dσ returns
  top and the exact cast has top as its sole fixed point.

## P3 and P4 · Hereditary closure and Church data correctness

The general target remains `V (Hereditary.raw τ) = Hereditary.raw τ`
for every one-atom simple arrow code τ. The atom and endomorphism cases
are DIV and SEMI by `ChurchNumeral.atom_raw_eq_div` and
`ChurchNumeral.endo_raw_eq_semi`. In particular both are closures.

For the Church code, `ChurchNumeral.raw_eq_top_iff` decides exactly when
the output is top in terms of the semantic condition
`∀ z, f (K z) z ⊑ z`. Failure supplies a context c successful on
`f (K z) z` and unsuccessful on z. The shared pair
`(DIV ∘ c, K z)` is admissible and its transport of f is top at every
argument. The diagonal condition is preserved by the raw cast.
`ChurchNumeral.raw_botIterator_cases` shows that applying any raw output
to the bottom iterator gives bottom, identity, or top. For a proper
output, any nonbottom transport at that iterator can be repaired to
identity by SEMI. Composition of the two admissible pairs keeps the
SEMI repair below the same raw output.

`ChurchNumeral.raw_fixes_of_top_or_treeCover` proves the sufficient
direction of P4 without P3. A finite join of partial Church trees can be
represented by one `Tree`, by joining the bodies under the same binders.
`ChurchNumeral.church_closure_and_data_iff_outputCover` proves that the
Church case of P3 and the remaining direction of P4 together are equivalent
to `ChurchNumeral.TreeOutputCover`. The theorem
`treeOutputCover_iff_finite` reduces that premise to the raw outputs of
closed finite Böhm trees. It obtains a finite source below the original
input by approximating through the entire observation of the cast.

`ChurchNumeral.ApplicativeRound.raw_eq` proves exact finite repair for
the bodies covered by `ApplicativeRound`. A body consists of base and
iterator heads, joins, bottom, or top. An iterator with one argument
recursively repairs that argument. A base head with extra arguments or an
iterator with missing or extra arguments rounds to top, with arbitrary
Böhm arguments allowed at an arity error. One finite exact pair realizes
the repair through every nested join. The retraction applies its input
to a stack `⊤^n, ⊥, ⊤`. The section adds a DIV guard to the padded
payload. The guard sees bottom at the nominal arity and top at each
nonzero shift used by the certificate.

The next case is a finite body with lambdas in a recursive payload, or
with balanced arity but invalid forwarding of answer binders. The arity
pair alone maps `λh x y. x ⊤` to zero, although the raw cast sends it to
top. This is checked by `ChurchNumeral.arity_only_misses_nonForwarding`.
Full Church output coverage and general hereditary closure remain open.
The existing `Hereditary.raw_closure_of_outputCover` continues to apply
to any type with its stated typed-output coverage premise.

`ChurchNumeral.internalJoin_counterexample` refutes the narrower reading
of P4 that permits finite joins only outside join-free trees. Its proper
fixed point is `λh x. h (x ⊔ h ⊥)`. Use the iterator
`h y = F ⊔ y (y ⊥ ⊤) ⊥`, which sends bottom, K and F to F and sends
`K ⊔ F` to top. At base K the fixed point returns top. Any finite join
of join-free trees below it returns at most `K ⊔ F`, because testing at
iterator I and base bottom rules out any branch ending in top. Two
trailing bottom arguments distinguish these outputs. P4 with the existing
`Tree` grammar allows the inner join in this witness.

## P5 · Exposition checks

`Behavior.rawSemi_cases` gives the complete SEMI case split as one
equation. `Behavior.div_rejects_nonstrict` gives admissibility and
`DIV ∘ f ∘ ⊥ = ⊤` under `f ⊥ ≠ ⊥`. `Behavior.boolNegation_k`,
`boolNegation_false`, `boolNegation_join`, and `boolNegation_comp`
give the four BOOL computations. `Behavior.booolNegation_join` gives
the BOOOL computation. These declarations are in
[`Hstar/PaperExamples.lean`](../Hstar/PaperExamples.lean).

| Paper equation | Declaration in `Hstar.Observation.Behavior` |
| --- | --- |
| (4.2), constant | `aBind_constant` |
| (4.3), composition | `aBind_comp` |
| (4.4), fusion | `aBind_fusion` |
| (4.5), head application | `aBind_head` |
| (4.6), join | `aBind_sup` |
| (4.7), join-preserving context | `aBind_preservesJoin_comm` |
| (4.8), pairing | `aBind_pair` |

The paper's appendix review box carries this mapping. The table in the
paper body is unchanged.

## P6 · Dependent products and typed fields

`TypeConstruction.IsClosure.dependentArrow` checks the finite dependent
function cast `λf x. b (a x) (f (a x))` for a closure a and a family b
that is closure-valued on the fixed points of a.
`TypeConstruction.isClosure_forall_closures` specializes to type passing
over V. The theorem concerns the dependent type constructor and its
closure law. A cast-inserting translation and typing soundness for
System F remain the separate task T4.2.

The typed-field theorem is `Polynomial.Cast.payloadMap_comm`, with
`payloadMap_comp_isClosure` for its composite. The resulting recursive
Scott numeral cast is checked by
`TypeConstruction.ScottNumeral.cast_isClosure` and `cast_unfold`.

## P7 · Statistics

The fully expanded `Term.aConstructorBody`, equal to
`Term.aConstructor` by `Term.aConstructor_def`, has 3,286,975 S,
3,611,262 K, and 10 J occurrences. There are 6,898,247 combinator leaves
and 6,898,246 application nodes, giving 13,796,493 total nodes.

The transitive declaration references of
`Hstar.Observation.Behavior.a_tfae` touch 150 project Lean files
containing 25,248 source lines. This counts whole files owning a referenced
declaration, including types and proof bodies, and excludes Lean and
third-party libraries.

## Reproduction

```sh
lake build
lake test
lake env leanchecker Hstar.BohmOut Hstar.PureRange Hstar.PolynomialInhabitants \
  Hstar.PolynomialDisambiguation Hstar.ChurchNumeralData Hstar.ChurchNumeralRounding \
  Hstar.ChurchNumeralJoins Hstar.PaperExamples
lake env leanchecker --fresh Hstar
lake env lean --run scripts/paper_stats.lean
make -C papers/acombinator
```

The full build and `lake test` passed, including the headline and import
checks. Ordinary replay passed for all eight changed proof modules and
fresh replay passed for `Hstar`. The audited declarations use only
`propext`, `Classical.choice`, and `Quot.sound`, or subsets of these.
The paper build passed and the source outside the seven review boxes
matches the pre-audit source. Replay uses Lean's kernel.
