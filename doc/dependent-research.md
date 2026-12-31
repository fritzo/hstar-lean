# Dependent types and Lean folds in a program algebra

Three paths now lead to ordinary program deductions. An independent
[dependent calculus](dependent-transfer.md) gives a translation of
derivations. A smaller class of [actual Lean functions](lean-folds.md)
admits evaluation into finite programs with proofs of faithfulness and
composition. The second result produces particularly small examples.
Neither gives general proof transfer from the Lean kernel.

[Changing one argument](fold-arguments.md) gives a third route for
specific operations. Seven ordinary equations prove map composition,
length preservation and mirror involution. A finite recursor supports
Lean list elimination with a motive depending on the whole list.

[Trace observers](trace-observers.md) compare two transition systems
after every shared finite input. They make induction on the reachable
states an ordinary program equation. For [intersections](search-boundary.md)
one may need to retain an explicit universal guard, even for two
retractions admitting such equations separately.

## When to keep a binder

Try three separate constructions for every type. First recognize
membership by an equation. Then try to observe agreement of two
programs on members. Finally try to eliminate the observation rules
inside the reference proof calculus. Success at one step can leave
the next step open.

* [Two relabelings](two-probes.md) characterize coordinate selection.
  They explain why [finite actions](finite-actions.md) have economical
  implementations and how to recover a [typed substitution](typed-substitution.md)
  from an operation on tests. [List reversal](machine-replay.md) gives
  a signed replay with two uses of a general machine rule.
* [Scott lists](observed-lists.md) and
  [dependent families](dependent-presentations.md) allow finite
  observation programs for many data types. [Lean vectors](lean-vectors.md)
  carry these through a genuinely length-dependent arrow. The
  [cost of arbitrary tables](vector-cost.md) suggests instead seeking
  common structure such as [causality](online-vectors.md).
* A [countable cover](observation-cover.md) is necessary for an
  observer. For [binary streams](binary-search.md), universal success
  still admits finite proofs by splitting the input. An
  [existential witness](stream-witness-rule.md) expresses this in the
  existing proof predicate. For arbitrary natural number streams even
  this repair can fail. A universal rule can survive all these limits.

## Start with the two-letter example

Two short programs suffice for every binary word. Write application by
juxtaposition, `I` for identity, `B f g x = f (g x)` for composition
and `S f g x = f x (g x)` for substitution. Then

```text
S B     x a b = a (x a b)
B (S I) x a b = b (x a b)
```

Compose the two programs in word order, starting with identity for
the empty word. This represents a free monoid. Every distinct pair is
incomparable by information order, and the signed Horn calculus proves
both negative comparisons. [Binary languages](binary-languages.md)
takes this further. Membership tests recover union, concatenation and
iteration from join, composition and Scott closure. They also exhibit
a distinction between equality of languages and equality of programs.

The route to the example starts with an ordinary Lean function taking a
type and constructor operations on it. Require that it respect every
map preserving the constructors. Evaluate at the free algebra of trees.
This gives a finite representation for any finite signature of a single
carrier. With an extra nullary symbol for a variable, the translation
takes substitution of one such operation into another to ordinary
program composition, even at arbitrary program inputs. A Lean function
using classical equality testing shows why the hypothesis matters.

## What a type contributes

Think of an open term as a program of its environment. A type can
canonicalize **observations** on that environment. Write `≤` for
information order, `∘` for composition and `R` for such a canonicalizer.
The useful equation is an order equivalence.

```text
f ≤ R g    iff    f x ≤ g x for every admitted x
```

This chooses the greatest representative and makes typed equality an
ordinary equation. [Observer types](observer-types.md) are precisely
[Scott closures preserving pointwise application](partial-substitution.md).
A Scott closure is monotone, extensive and idempotent. One
[finite classifier](observer-universe.md) `U` collects these types.
[Four program comparisons](restriction-principle.md) suffice to derive
the quantified restriction principle over a base containing
[annihilator comprehension](internal-collection.md), program algebra
and logical bridges.

Three-valued tests fit this picture. Let `BOT` and `TOP` be the least
and greatest programs, with `I` the successful test result. The
[composition test](composition-test.md) says that `p ≤ B p` picks out
exactly these three values. A [guarded substitution](guarded-substitution.md)
acts by `r g x = p x (g (c x))`, with test `p` and decoder `c`.
If `G` classifies guarded substitutions and `V` forms Scott closures,
then `V ∘ G ∘ V = U`. Idempotent guarded substitutions also support a
domain of exactly the two Boolean selectors, beyond the observer types.

Other experiments locate important limits. [Tests](dependent-tests.md)
can express a section condition by an equation even when no test
recognizes all those sections. [Generated inputs](generated-domains.md)
and [fiberwise recursion](fiber-recursion.md) give useful positive
rules. [Apartness](apart-types.md) as a single negative atom already
gives an exact hierarchy under program reductions. Its
[refinement logic](refinement-transfer.md) transfers proofs. Expressive
complexity of membership alone says little about proof strength.

## Where a program suffices

The [section theorem](section-programs.md) proves unique existence of a
program building all canonical dependent products for a given domain.
It also rules out a uniform program choosing those builders for all
domains. Use the explicit builder when a principal test is available.
The [adjunction and principal test criteria](sparse-duality.md) can
remain equations and inequalities. The graphs have a unique partner
when defined. Encoding such operations as binary tables is wasteful
even at low density. Use a program constant for a continuous operation
in the completion and reserve a separate unary function for an
essential discontinuous operation.

## Where the proof obligations lie

Partial equivalence relations handle [dependent equality](family-equality.md)
and [lowering](family-lowering.md). The source permits explicit
substitution, dependent products and sums, equality, proof erasure and
an observer universe. This universe has a self code but no code former
for arbitrary dependent products. Allowing the interpretation of each
other code to vary gives [polymorphic identity](variable-interpretation.md)
and [constructor tree representation](church-representation.md).
[Extraction](church-extraction.md) is executable on closed typed data.
[Comparison](church-decision.md) produces equality or two negative
order facts over background laws. The source proof of typability is
still external. Proof existence in Lean is distinct from serialization
of a short proof trace or discovery during bounded saturation.

For self-hosting, [the fixed-point replay](fixed-replay.md) is the
most direct check. All 29 signed uniqueness entries are eliminable
over the specified base, including in future extensions. The base
includes substantive principles. This leaves open how far a compiler
can reduce the assumptions used across the full verification corpus.

## Next experiments

The strongest next test would combine the two paths. Add a genuine
dependent eliminator for one inductive family to the source and try
to retain the operational representation theorem. For an engineering
comparison, replay equalities and both signs for short words, then
compare canonical language programs with programs assembled from the
same letters by composition and join. Count missing intermediate terms
and new ordinary program facts in the actual saturation engine.

```sh
lake build Hstar.Oracle.DependentExport Hstar.Oracle.ChurchFast Hstar.Oracle.ChurchTyping
lake build Hstar.Oracle.ChurchSubstitution Hstar.Oracle.ChurchOperatorOrder Hstar.Oracle.BinaryStar Hstar.Oracle.BinaryBranch
lake env lean scripts/church_demo.lean
lake test
```
