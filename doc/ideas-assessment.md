# Using the old notes

Assessment after reading `ideas.md`, at the development following `d3d9822`.
The notes suggest useful directions; they do not supply the missing A proof.

Update at `b6733c1`: the proposed SEMI annotation/separation direction below
has succeeded. [SEMI definability](semi-separation.md) and the greatest
admissible section of evaluation at I are now proved. The assessment below
records the earlier research choices. A definability was subsequently
proved at `f88067c`; see [the A review guide](a-review.md).

## Most useful: organize by sections

This fits the asymmetry now proved in Lean: retractions sharing a section
are closed under joins, but sections sharing a retraction need not have
any common admissible upper bound. It also fits Fritz's construction-quoting
suggestion: retain the quoted section and join certified retractions when
those section representations agree.

A concrete instance is now proved in `ContinuationClosure.lean`. Write
`C x k = k x`, `E_x f = f x`, and define

```text
T r q x = r (q ∘ CB (E_x))
R₀      = E_I
R_all   = V T R₀.
```

The crucial equation is

```text
T r (C f) x = r (C (f x)).
```

Thus T preserves `r ∘ C ≤ I`. The verified fixed-point unfolding theorem
makes closure under T admissible as well. Because the base is exact,
`R_all ∘ C = I`. The old notes' n-ary retractions satisfy

```text
Rₙ q x₁ ... xₙ = q (λk. k x₁ ... xₙ),
Rₙ ≤ R_all.
```

One finite closed SKJ pair therefore dominates every `(Rₙ,C)` and permits
an observation to use several arities. This is a new sound candidate move,
not a greatest-partner theorem and not a completeness theorem. The old
candidate has not silently been enlarged.

For general quoting, syntactic equality is a sound decidable sharing test.
It can miss semantically equal sections with different syntax. A family
computed by a Lean program is also not automatically a finite SKJ witness:
the quoting/checking/enumeration interpreter would need its own verification.
`Archive/QuotedPairs.lean` now implements the certificate language: each successful
construction carries admissibility, the join rule checks finite syntax
equality, and every output pair has finite pure SKJ representatives. It does
not assert a finite interpreter for the whole enumeration or completeness.

There is a checked mixed-arity witness for this sharing rule. Both R₀ and R₁
satisfy `r r BOT TOP = BOT`, but their joined retraction satisfies
`r r BOT TOP = TOP`. The joined pair remains admissible with the same
continuation section. `continuationArity_join_observation` proves these
equations. Thus the join can retain an observation absent from both separate
Church-pair alternatives. This still does not refute coverage by other pairs.

## SEMI: annotation is a concrete separation design

The annotation rules give more substance to specialization and bubbling
than the earlier informal plan. The first obligations are a terminating
procedure on finite normal trees and a map from every reported clash to a
checked generated conjugation witness. Ordinary simple-type unification
alone does not establish the needed universal property: exchange is an
endomorphism at suitable homogeneous function types but is not below I.
The annotation must retain distinctions among independently instantiated
type variables. The admitted Coq skeleton supplies no proof of this step.

SEMI raise would also turn the already verified wide continuation section
into the greatest partner of evaluation at I. This makes a parallel effort
on separation worthwhile without assuming it solves arbitrary A pairs.

## Small derivations and experiments

The derivation of `(lower,K)` and the weaker push pair are useful finite
checks, but removing an existing sound seed is not a priority. The Rₙ
family and stronger SEMI-based continuation sections are better stress
pairs for callbacks with multiple retraction uses.

The guarded-continuation experiment at depth three and fuel 3,000 checked
1,000 callback templates, with 738 positive templates and no bounded gap.
The guard calibration passed, and 43 positive templates were additional
to those observed on the original three stress pairs. This is a restricted
test, not coverage evidence for arbitrary contexts. An earlier attempt at fuel
10,000 was interrupted for cost, without a mathematical conclusion.

## A distinction corrected in the summary

The example described as “A does not preserve joins” concerns the function
returned by A, not A's action on callbacks. A Church pair always preserves
joins of callbacks. `Pair/Aggregate.lean::generatedPairs_preservesJoin`
checks this for the existing aggregate without assuming linearity of the
pair components. On the constant callback `λr s.g`, the aggregate returns
any definable g; consequently its outputs need not preserve joins.

## Remaining central question

The useful shift is from seeking a greatest partner for every retraction
to generating compatible retractions for a fixed section. Greatest
retractions for arbitrary sections may themselves be undefinable, so the
construction should seek observation-wise coverage by a sound enumerable
family. The present shared-section closure solves one family only. General
finite-normal-section coverage and SEMI canonical separation remain open.
