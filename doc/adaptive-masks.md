# Adaptive normalizing masks at every finite rank

The arbitrary-rank construction and its density consequence are now
checked in Lean. `Archive/AdaptiveDensity.lean::A_eq_sSup_adaptivePairs` proves

```text
A = ⨆ { embed ⟦Term.adaptivePair d r s⟧ |
          d : Nat, r s : Bohm 0,
          adaptivePairAdmissible d r s = true }.
```

Every indexed term is finite SKJ. Acceptance is a total Boolean test of an
explicitly computed normal composite; no semantic admissibility oracle
occurs in the indexing family. The [historical certificate implementation](quoted-enumerator.md)
enumerates this family. The current finite term uses the packed-pair
construction described in the [A review guide](a-review.md).

The construction answers the normalization/density question by allowing
adaptive finite projections. It does not prove normalization for every
fixed-width family `wideMask d width`, or for the original qₙ sequence.

## Certificate language

`CutProgram` retains finite projection nodes and compiles each of them to
the original SKJ basis. `CutDecoration` inserts projection cuts at selected
source nodes. It preserves capture-avoiding substitution and composes
successive refinements.

`CutNormalization` is finite proof data. Its ordinary rules cover BOT, TOP,
neutral heads, application, beta reduction, lambda, kappa, and both join
branches. Three additional rules support the induction:

- `project` retains a certificate after a finite decoration of its source
  and pending arguments. It can be used repeatedly.
- `arrowApply` consumes a projected argument, using a shared finite chain
  for the domain mask and a finite projection for the codomain.
- `ignorePartial` and `ignoreFull` use an explicit finite BOT probe after an
  ignored argument prefix. Probe arguments have a decidable syntactic zero
  form; their bodies may be arbitrary programs.

`CutNormalization.decorate` interprets every certificate, including any
later decorations, into a computed finite normal tree and equality uniform
over all free-variable assignments. Its recursion follows smaller input
certificates. It uses no semantic choice to select output syntax.
`IgnoredMasks.lean` proves that a projection cannot recover an ignored
argument: after k ignored inputs only its computable residual codomain
acts on the remaining value.

`Cut/NeutralApplication.lean` constructs a certificate after appending a
neutral variable. Appending a BOT-cut variable then follows by `project`;
its denotation is BOT under every environment and remains so after
substitution. This supplies finite BOT probes without normalizing an
untyped application by search.

## The well-founded rank induction

The checked construction uses two interfaces:

```text
Head(d): Given certificates for F and its argument programs,
         synthesize p of rank d and a certificate for (p F) args.
Sub(d):  Given a source certificate and a certified head H,
         synthesize one rank-d chain for every designated occurrence
         of H in the source program and its pending arguments.
```

Other source variables remain neutral; several variables may designate the
same head. Target contexts contain at least one variable, sufficient for
the final open composite. A finite chain stores nested root cuts and has
one computed finite projection as its semantic composite. Chains commute
with renaming, so the same closed mask choice works outside a binder.

The order is

```text
Head(0), Sub(0), Head(1), Sub(1), … .
```

`Head(0)` ignores as many inputs as the pending argument list contains and
uses the certified finite BOT probe. No rigidity bound on a generated normal
tree is needed.

To obtain `Head(d+1)`, append a fresh neutral h to F's certificate. Use
`Sub(d)` to replace h by a masked first argument a a₁. Use `Head(d)` on the
certified program `F (a a₁)` and the remaining arguments, obtaining b.
The arrow a → b has rank d+1. Domain refinements remain as a chain in the
certificate. The function is never replaced by its semantic normal
representative.

`Sub(d)` recurses on the input certificate, mutually with its list of
argument certificates. Process siblings and join branches successively.
If one call refines H to q H, `project` retains every earlier certificate
by inserting q at all marked copies of H. The same refinement is applied
to pending arguments. All refinements have rank d, so their composition
has rank d.

At a designated neutral head, first process all argument certificates with
one shared chain. `Head(d)` gives a complete head-application certificate.
Only then insert its new cut at the marked occurrences inside the argument
programs. The head occurrence already has that cut. This ordering proves
the entire application normal; separate normalization of the arguments
would not suffice.

At a fixed rank every recursive call follows a proper source-certificate
constructor. A head construction may create larger source syntax, but
calls the previous rank. `Adaptive/Masks.lean::adaptiveMaskSolvers` implements
this order as a total finite-data construction. The induction does not
charge generated wrappers against a source-size bound.

## From substitution to pairs

For finite normal r,s, `Cut/NormalTrees.lean` supplies explicit source
certificates. Normalize the state `r h` under the one shared replacement
`h := p (s x)`, with x a neutral variable. The construction returns a rank-d
projection p and a certificate for `r (p (s x))`.

Set P = p → p. Idempotence of p gives

```text
(P r) ((P s) x) = p (r (p (s (p x)))).
```

The interposed normal tree is correct under every environment, so the
existing finite projection normalizer can mask its free x and its result.
`Adaptive/PairNormal.lean` thus computes the whole composite at rank d+1,
without an admissibility assumption on the source. Identity comparison of
that normal tree is the exact Boolean test `adaptivePairAdmissible`.
An admissible source always passes because both fields were lowered.

The previously proved ranked-mask context theorem retains every whole-pair
observation once d is large enough. Combining it with finite normal
component approximation proves `A_eq_sSup_adaptivePairs`. Shared occurrences,
duplication, and both fields are retained jointly.

## Remaining implementation obligation

The checked theorem supplies the syntax-valued algorithm, its Boolean
admission test, and density. It does not by itself compile that algorithm
or the complete enumeration into one finite SKJ term. A verified quoted
interpreter/enumerator is now on the critical path. The finite-seed
`pairClosure` theorem does not automatically provide this implementation.

## Bounded prototype

`Search/adaptive_masks.py` is an unverified exploratory implementation:

```sh
python3 Search/adaptive_masks.py --count 80 --depth 4 --size 14 --open-terms
```

This run completed 830 cases with no unknown outcomes, including earlier
loop examples, joins, binders, and open substitutions. A larger run reached
rank five but hit normalization budgets and its time limit; those outcomes
are unknown. The Lean certificate construction above, rather than these
experiments, proves the arbitrary-rank result.
