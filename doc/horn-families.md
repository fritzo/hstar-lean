# Inference over code and zero-equation families

A single closure implements modus ponens for arbitrary input tables on
hybrid codes. A second construction uses the existing combinator for
admissible pairs to index rules by true zero equations. Neither construction
requires a numerical encoding of addresses. Both separate the source of
the facts from the operation that closes them under inference.

## One antecedent at a time

Detachment produces a whole function of the consequent. Let `E` enumerate
addresses, so `E f` is the join of `f a` over addresses `a`. Write `R a b`
for the address of an implication, `I` for identity, `BOT` for the least
element, `≤` for Scott order, and `V` for Scott closure. Juxtaposition
denotes application and `∘` denotes composition. Define

```text
G = E (λa t. t a (t ∘ R a))
M = V G
```

If `M t = t` and `I ≤ t a`, then `t ∘ R a ≤ t`. In particular
`I ≤ t (R a b)` now entails `I ≤ t b` for any `b`. The compiled
implication has two variables, the table and the antecedent. There is
no enumeration of possible consequents in this step. Theorem
`Horn.fixed_detach` needs only the membership certificate
`(λf. f a) ≤ E` and places no restriction on the initial facts.

For an arbitrary seed `p`, take `t = M p`. If the addresses are closed
under `R` and each `p a` is either identity or bottom, then
`I ≤ t a` holds exactly when there is a finite derivation of `a` using
seed hits and modus ponens. The direction from a hit to a finite proof in
`Horn.Language.exact_iff` follows from an invariant closed under
arbitrary joins. Every answer stays below identity, and a query without
a finite derivation stays at bottom. This also handles circular dependencies.

The table is a parameter. A database can provide positive lower bounds
on it as they become available. The absence of a fact in a finite database
does not establish a negative answer. A rule asserting a new seed hit
still needs its own semantic justification.

## Which equality is safe?

A quotient can erase the entire consequent of an implication. In
`Horn.Hybrid`, the usual application constructor stores a pair under
two sum tags. Let `b` be the bottom leaf. Suppose the initial table
accepts exactly the addresses whose evaluation is bottom. Under ordinary
application, both `b` and `R b x` qualify for every `x`. Detachment
immediately derives everything (`quotient_collapse`). The bug is the
choice of representation for the initial facts. Detachment is sound
for that table.

Structural equality against the bottom leaf gives exactly that leaf
after closure (`structural_leaf`). It is implemented by the structural
equality program for the code shape. An alternative evaluator interprets
the implication branch as Church pairing. Pair order reflects both fields
(`Horn.pair_order`), and a pair cannot be bottom. With the corresponding
semantic bottom test, closure then leaves the initial facts unchanged
(`quotient_pair`). These two quotient theorems assume a comparator
correct for the respective evaluator. No new comparator is implemented
here. The proof concerns this particular seed, without asserting that
arbitrary untagged formulas are protected from every collision.

Changing that evaluator preserves the addresses, the enumerator and
the closure operator itself (`same_addresses`, `same_enumerator`,
`same_table`). Only the seed changes. A separate reusable criterion
for transporting derivations along a relation is `Language.transport`.
It requires transport of seed facts and compatibility in the consequent.

## Indexing by true equations

The admissible-pair constructor `A` gives an exact test by order.
Write `⟨h,x⟩` for the Church pair `λf. f h x`, and `K x` for the constant
function returning `x`. Let `Z` denote the existing `boundPairs` term
from `BoundPairs.lean`.

```text
Z = A (λr s. ⟨r, s BOT⟩)

⟨r,s⟩ ≤ A       iff  r ∘ s ≤ I
⟨h,K x⟩ ≤ A     iff  h x = BOT
⟨h,x⟩ ≤ Z       iff  h x = BOT
```

The first reflection uses composition as the observer. The third uses
identity. In particular, for the greatest test `ann(y)` vanishing on
`y`, `⟨ann(y),x⟩ ≤ Z` is equivalent to `x ≤ y`. This equivalence is useful
whenever such a test is available. The map taking arbitrary `y` to
`ann(y)` is antitone and is not assumed to be a combinator.

The theorem `Horn.zero_schema` combines this binder with Scott closure.
For any binary family `f` of operations and generator `g`,

```text
Z f ≤ V g   iff   ∀ h x t, h x = BOT → g t ≤ t → f h x t ≤ t.
```

Thus a single comparison certifies all the instances. Once a particular
pair is known to lie below `Z`, applying it to `f` gives the corresponding
instance by monotonicity. Both fields refer to the same witness. Taking
their projections independently would lose that property.

## General families and limits

The general construction allows distinct parameter spaces for facts and
two-premise rules. `Horn.Family` supplies an enumeration equation. The
instances `codeFamily`, `pairFamily`, and `zeroFamily` use code trees,
admissible pairs and vanishing pairs respectively. `Program.exact_table`
and `Program.exact_hit` establish exactness when the input tests and
queried rows take only identity and bottom at the required addresses.
This condition concerns observations, not all inputs to the program.

The construction does not yet instantiate every arithmetic schema in
`HornArithmetic`. In particular a finite presentation of capture-avoiding
substitution and the eigenvariable conditions is still needed. The
two-variable detachment rule makes no claim about widths of actual
saturations.

## Review

The following commands build and check the four modules.

```sh
lake build Hstar.Oracle.HornCodes Hstar.Oracle.HornZeros
lake env leanchecker Hstar.Oracle.HornFamilies Hstar.Oracle.HornDetachment Hstar.Oracle.HornCodes Hstar.Oracle.HornZeros
lake test
```
