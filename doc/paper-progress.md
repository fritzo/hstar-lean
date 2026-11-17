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

P3 is proved by `Hstar.Hereditary.closure_raw` with no output-coverage
hypothesis. For every `τ : Hereditary.TypeCode`,

```text
V (Hereditary.raw τ) = Hereditary.raw τ.
```

Here `TypeCode = ProbeType Unit` contains exactly the finite simple arrow
codes over one bound atom. `Hereditary.raw_isClosure` gives extensivity and
idempotence on all concrete behaviors. The finite generator and its exact
denotation as the completed admissible-pair supremum are unchanged.

The construction uses exact pairs satisfying `r (s x) = x`. Their finite
probe stacks have distinct markers for bound variables, a clock detecting
arity shifts, and selectors for a marker environment and result tag.
Ranked guards compare forwarded arguments against the expected markers.
`Hereditary.Forwarding.cancel` proves exact cancellation by induction on
the sum of the marker and test ranks. `observe_failed_eta` detects any
failed finite eta comparison within the specified size bounds. Fresh
marker environments preserve distinct variables when entering recursive
payload binders. The pair is shared across all joined branches.

`Hereditary.raw_finite_eq_probe` proves that one such pair attains the raw
cast on each closed finite Böhm source, for every type code. The comparison
inducts on source size with pending typed arguments recorded separately.
At a typed head, argument comparisons decrease the type size. Composing any
further admissible transport with the attaining pair gives one admissible
transport of the original source, proving `raw_finite_idempotent`.
Approximating a successful observation through both casts by one finite
source then proves idempotence on arbitrary behaviors. This uses the whole
context, including all duplicated occurrences of its input.

P4 is proved by `Hstar.ChurchNumeral.raw_fixed_iff_top_or_finite_joins`.
For every behavior f,

```text
raw f = f ↔ f = TOP or
  every successful context on f succeeds on a finite join of
  partial Church trees below f.
```

The `Tree` grammar permits joins under successors as well as outside them.
`raw_fixed_iff_treeCover` gives the equivalent single-tree formulation,
since joining bodies under their common binders represents any finite
join. `raw_finiteTree` supplies an explicit `finiteTree b` with
`raw (b.denote Fin.elim0) = (finiteTree b).term.denote Fin.elim0` for every
closed finite Böhm tree b. The repair recursively handles payload binders
and tests answer-variable forwarding by finite eta comparison. Invalid
arity or forwarding raises the result to top. The logical relation bounds
every admissible transport above by this repair, and one exact ranked pair
witnesses the reverse inequality for the entire tree.

`treeOutputCover_iff_finite` lifts the finite result to arbitrary
observations, giving `ChurchNumeral.treeOutputCover` and
`ChurchNumeral.typedOutputCover`. The stronger general
`Hereditary.TypedOutputCover τ` remains task T3.4. P3 has an unconditional
proof through finite attainment, so this stronger premise is unnecessary
for either paper claim.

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

The recursive `ABindSmall.term` has 8,966 S, 9,951 K, and 7 J occurrences.
There are 18,924 combinator leaves and 18,923 applications, giving 37,847
total nodes. `ABindSmall.term_eq_A` proves equality with the completed
pair supremum. The term and both size counts are reproduced by
`lake env lean --run scripts/paper_stats.lean`.

The fully expanded `Term.aConstructorBody`, equal to
`Term.aConstructor` by `Term.aConstructor_def`, has 3,286,975 S,
3,611,262 K, and 10 J occurrences. There are 6,898,247 combinator leaves
and 6,898,246 application nodes, giving 13,796,493 total nodes.

The transitive declaration references of
`Hstar.Observation.Behavior.a_tfae` touch 150 project Lean files
containing 25,295 source lines. This counts whole files owning a referenced
declaration, including types and proof bodies, and excludes Lean and
third-party libraries.

## Reproduction

```sh
lake build
lake test
lake env leanchecker Hstar.BohmOut Hstar.PureRange Hstar.PolynomialInhabitants \
  Hstar.PolynomialDisambiguation Hstar.ChurchNumeralData Hstar.ChurchNumeralRounding \
  Hstar.ChurchNumeralJoins Hstar.PaperExamples
lake env leanchecker Hstar.HereditaryProbes Hstar.HereditaryProbeStacks \
  Hstar.HereditaryProbeFrames Hstar.HereditaryForwarding \
  Hstar.HereditaryTypedSpines Hstar.HereditaryHeadComparison \
  Hstar.HereditaryClosure Hstar.ChurchTreeRepair
lake env leanchecker --fresh Hstar
lake env lean --run scripts/paper_stats.lean
make -C papers/acombinator
```

The full build and `lake test` passed, including the headline and import
checks. Ordinary replay passed for the eight new P3/P4 proof modules and
fresh replay passed for `Hstar`. The audited declarations use only
`propext`, `Classical.choice`, and `Quot.sound`, or subsets of these.
The paper build passed and the source outside the seven review boxes
matches the pre-audit source. Replay uses Lean's kernel.
