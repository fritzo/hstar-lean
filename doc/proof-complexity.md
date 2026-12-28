# Proof complexity and space in an extensional truth store

An equality graph (e-graph) can store a certified equation once and use it
in many contexts. In the contextual theory $H^*$ of the nondeterministic
combinator calculus, some single equations of this kind have arbitrarily
large proof certificates relative to their written size. Others have no
certificate in a given sound computable checker. The same examples give
large families of queries that follow from one imported equation. These
are claims about certificate size and the number of stored facts in a
specified representation. They complement the search cost models in
[The Extensional Atlas](extensional-atlas.md) and
[Enumeration speedup](enumeration-speedup.md). See [Strong proof systems with narrow proofs](narrow-proofs.md)
for a measure of the additional terms required by a derivation.

## Equations, certificates, and size

A closed term in `Hstar.Term` is an application tree with leaves labeled
`S` (substitution), `K` (the constant-function combinator), and `J`
(binary join). The calculus with these three combinators is called SKJ.
Write $|t|$ for the leaf count of a raw term $t$ and use application
associated to the left. `denoteTerm` maps a term to its contextual
behavior in $H^*$, and an equation is true when its two terms have equal
denotations. `BOT` and `TOP` are fixed closed terms for the least and
greatest behaviors. `DIV` is a fixed closed term which sends an
unobservable input to `BOT` and an observable input to `TOP`. Here
“diverges” and “halts” mean that this observation test fails and succeeds,
respectively. On terms produced by the compiler's halting reduction, this
agrees with program divergence and halting on input zero.
[Finite divergence test](../Hstar/Div.lean) ·
[Halting reduction](../Hstar/EGraph/DivObstruction.lean)

Let $V(u,v,\pi)$ be a total computable Boolean checker on two raw terms
$u,v$ and a finite binary string $\pi$. Soundness means that acceptance
implies a true equation $u=v$. Let $p_V(u,v)$ be the minimum bit length
$|\pi|$ of an accepted certificate, with $p_V(u,v)=\infty$ when there is
none. The certificate is measured separately from the input terms.
Bounded certificate search is decidable because there are finitely many
binary strings of any bounded length. Checking time can be any computable
function. Lean represents these strings by natural numbers. Certificate
number $p$ is the binary expansion of $p+1$ with the leading one removed.

Use the closed Church pair combinator `pair`, where `pair a b f = f a b`
for fields `a`, `b` and selector `f`. Define the raw terms

```text
guard(y) = pair K y
T(u,y) = J (DIV u) (guard(y))
```

The projection test `(guard(y)) K BOT BOT = K BOT BOT = BOT` holds in
$H^*$ for every $y$. Applying `TOP` to the same three arguments returns
`TOP`, so `guard(y)` always denotes a behavior distinct from `TOP`.
Consequently, in $H^*$,

- `T(u,y) = guard(y)` holds exactly when $u$ diverges.
- `T(u,y) = TOP` holds exactly when $u$ halts.

Each occurrence of a named combinator here stands for its fixed SKJ
implementation. The map from $y$ to `T(u,y)` is injective on raw syntax
for fixed $u$, and $|T(u,y)|=|u|+|y|+C$, where
$C=|J|+|\mathrm{DIV}|+|\mathrm{pair}|+|K|$.
[Raw syntax](../Hstar/Syntax.lean) ·
[Church pair implementation](../Hstar/Combinators.lean) ·
[Additivity of leaf count](../Hstar/Diffusion/FiberEntropy.lean)

For each integer $n\ge 1$, let $N_n$ be the number of raw terms with
exactly $n$ leaves. The tree shapes are counted by the Catalan number
$\mathrm{Cat}_{n-1}=\binom{2n-2}{n-1}/n$, and each leaf has three labels,
so $N_n=3^n\mathrm{Cat}_{n-1}$. For $n\ge 2$,
$N_n/N_{n-1}=12-18/n\le 12$. In particular, for any integer offset $d$
with $0\le d<n$, the ratio $N_{n-d}/N_n$ is at least $12^{-d}$.

## A. A fixed family with no certificates

**Claim.** For every sound computable $V$, some divergent term $u_*$ has
$p_V(\mathrm{DIV}\,u_*,\mathrm{BOT})=\infty$ and, for every closed $y$,
$p_V(T(u_*,y),\mathrm{guard}(y))=\infty$.

Enumerate terms $u$ for which $V$ accepts a certificate of either
`DIV u = BOT` or `T(u,y) = guard(y)` for some $y$. The enumeration is
effective by searching over $u$, $y$, and certificate strings. By
soundness and the guard test, all enumerated inputs diverge. If the
enumeration covered all divergent inputs, pulling it back along the
computable map from program codes to closed halting-test terms would
enumerate the complement of the halting problem. That complement is not
computably enumerable. Thus some divergent term $u_*$ is missed by both
certificate searches. The two compiler equivalences are
`denoteTerm_div_haltTerm_top_iff` and
`denoteTerm_div_haltTerm_bot_iff`.
[Halting reduction and enumerability obstruction](../Hstar/EGraph/DivObstruction.lean)

For every $n>|u_*|+C$, exactly $N_{n-|u_*|-C}$ distinct left-hand terms
in the size-$n$ layer give these true, uncertified equations. Their
fraction among **all raw left-hand terms** in that layer is at least
$12^{-(|u_*|+C)}$, a positive constant depending on the witness. The
workload asks for one equation with its specified right-hand side for
each selected left-hand term. The denominator here counts raw terms in
one layer.
[Checked theorem `exists_uncertified_density`](../Hstar/EGraph/ProofComplexity.lean)

There is also a cumulative quotient bound. Let $Q(n)$ be the number of
distinct behaviors with a representative of at most $n$ leaves, and let
$d=|u_*|+C$. Applying a Church pair to the selector `K I` recovers
its second field, where `I = S K K` is the identity combinator.
The guard therefore preserves distinctions between payload behaviors.
Choose one minimum-size representative for each of the $Q(n)$ payload
behaviors. The guarded equations yield $Q(n)$ different left-hand
behaviors among the $Q(n+d)$ behaviors in the larger ball. At arbitrarily
large $n$, $Q(n+d)\le 12^d Q(n)$. Otherwise the counts along radii spaced
$d$ apart would eventually grow at least as fast as $12^n$, contradicting
the checked upper bound $Q(n)\le \tfrac12(23/2)^n$. At those radii,
the selected behaviors occupy at least a $12^{-d}$ fraction of the ball.
The missing certificates concern the specified written equations for
those behaviors. Changing representatives changes the checker input.
[Checked quotient-density theorem `exists_uncertified_quotient_density`](../Hstar/EGraph/ProofComplexity.lean) ·
[Checked cumulative upper bound](../Hstar/Diffusion/QuotientZeta.lean)

## B. Finite certificates exceeding any computable bound

**Claim.** Fix a sound computable $V$ and a total computable function $F$
from natural numbers to natural numbers. Suppose $V$ accepts some
certificate of `DIV u = TOP` and of every `T(u,y) = TOP` whenever $u$
halts. Then for infinitely many $n$ there is a halting term $u$ with
$k=|u|$ and $n=2^k+k+C$ such that

- $F(n)<p_V(\mathrm{DIV}\,u,\mathrm{TOP})<\infty$.
- $F(n)<p_V(T(u,y),\mathrm{TOP})<\infty$ for every $y$ with $|y|=2^k$.

For any input $u$, compute $k=|u|$ and $n=2^k+k+C$. Search all
certificates of length at most $F(n)$ for `DIV u = TOP` and for
`T(u,y) = TOP` with $|y|=2^k$. This finite search defines a decidable
subset of the halting inputs by soundness. If it missed only finitely
many halting terms, adjoining those terms to the subset would give a
decision procedure for halting on raw terms. The compiler reduction
rules this out. Therefore infinitely many halting terms have no hit in
the bounded search. There are finitely many raw terms at each size, so
these witnesses have unbounded $k$ and yield infinitely many different
$n$. The coverage assumption on $V$ gives finiteness of the shortest
certificates. With soundness alone the argument gives $p_V>F(n)$, which
also allows $p_V=\infty$.
[Checked undecidability theorem `no_computable_div_decider`](../Hstar/EGraph/DivObstruction.lean)

At each witness size $n$, the fraction of all raw size-$n$ left-hand
terms certified only above the bound, for the fixed right-hand term
`TOP`, is at least

$$
\frac{N_{2^k}}{N_n}\;\ge\;12^{-(k+C)}\;\ge\;
12^{-C} n^{-\log_2 12}.
$$

Here $\log_2$ is the base-two logarithm and the last inequality uses
$2^k\le n$. All the left-hand terms in this family denote the same
behavior. Including the core equation in the search also gives a
storage comparison with a repository that already shares one proof
across contexts. The written core has $k$ leaves plus fixed overhead
across its two terms. Its shortest $V$-certificate exceeds $F(n)$ along
with the certificates of the contextual equations.

The halting family contributes a single distinct behavior, so its
raw-term density gives no analogous quotient-density lower bound.

Lean checks the cardinality comparison before dividing in
`queryLayer_density`, and uses the simpler integer denominator
$12^C n^4$ in `exists_long_proof_density`. It follows from
$12^k\le (2^k)^4\le n^4$. The theorem uses the same coverage hypothesis
as the note. `Checker.hasLongProof_iff_shortest` gives the equivalent
statement about a shortest accepted certificate.
[Checked density and shortest-proof theorems](../Hstar/EGraph/ProofComplexity.lean)

## Space accounting

Compare persistent representations for one family at a time. Count
imported ground equations and retained certificate bits separately.
Charge stored term syntax separately as well, so an equation between
already interned terms can be recorded as two references, while writing
the core terms from scratch costs space proportional to $k$ plus a
constant in a fixed syntax encoding. Here $k$ is the leaf count of the
core input in either family.

| Representation | Space for the family |
| --- | --- |
| Exact-match cache that materializes every contextual query | One record per written equation, even with shared term syntax. This gives $N_{n-\lvert u_*\rvert-C}$ records at size $n$ in A and $N_{2^k}$ at a witness size in B. |
| Repository retaining a certificate checked by $V$ for the shared core | One equation and one certificate suffice as input to the same contextual inference rules. In B the core certificate uses more than $F(n)$ bits. In A a $V$-certificate for the core does not exist. |
| Store accepting a certified core as a trusted fact | One imported equation suffices with the same contextual inference rules. A proof can live in a separate archive if replay or provenance is required. |

The inference rules in the last two rows are application congruence and
the join identities `J TOP x = TOP` and `J BOT x = x`, where `x`
stands for any closed term. These identities must be available as
background rules for this particular comparison. Importing
`DIV u = TOP` or `DIV u = BOT` then gives the corresponding equation
for every payload by replacing the first join argument. If the store
materializes query terms or their classes, those nodes and their indexes
contribute to its space. The one-equation count concerns the persistent
facts needed to derive answers on demand. It also applies to a proof
repository that imports the same fact and supports the same inference.
For a concrete implementation comparison, measure the extra serialized
bytes required beyond a common base to answer the same query family.
Report the bytes for term syntax and identifiers, graph or index records,
and retained certificates. Compare stores under the same policy for
trusted imports and proof replay.

`queryLayer_card_le_exactMatch` proves the exact-match record lower
bound, and `derives_query_of_import` proves the reuse claim for an atlas
whose background derivation supplies the relevant join identity.
[Checked record and derivation bounds](../Hstar/EGraph/ProofComplexity.lean)

There is a checked example of amplification using application congruence
alone. The theorem `congruence_amplification_exp` starts from one imported
equation between syntactically distinct terms with the same denotation.
For any natural number $r$, it constructs $2^r$ different raw terms
whose $4^r$ ordered pairs are all related by the deductive closure of the
import. This counts consequences of a single stored equation. A finite
graph implementation may also store the query terms, equivalence-class
metadata, and indexes, so its total space depends on how it represents
and serves the workload.
[Checked congruence amplification](../Hstar/EGraph/Advantage.lean)

The same accounting applies to several libraries sharing an
implementation interface. Suppose $k\ge 1$ libraries use syntactically
different but extensionally equal implementations, and each states the
same $m$ contextual properties with its own implementation name. For
equational properties expressed by common term contexts, $k-1$ bridge
equations connecting the implementations and one copy of each of the
$m$ properties suffice to derive every library's version. A materialized
exact-match cache needs up to $km$ distinct property records, with
equality when all versions are syntactically distinct. Any repository
that follows the same bridges by transitivity and congruence can share
those records. `libraryRecords_card_le` bounds the number of shared
records, and `derives_library_property` derives the two sides of a
property with independently chosen implementation names.
[Checked library sharing](../Hstar/EGraph/ProofComplexity.lean)

## Sound merge and Lean scope

Workers can use different checkers and search strategies as long as
their imported facts are sound for the same concrete $H^*$ denotation.
An `Atlas` records positive order facts and negative separations.
`Atlas.merge` takes their union, `Derives.sound` proves soundness of the
positive deductive closure, and `Atlas.consistent` proves that this
closure is disjoint from the negative facts. This argument uses common
semantic soundness. A separate Hilbert–Post maximality theorem for the
full closed contextual order explains why consistency forces agreement
with that denotation for extensions of the full theory. In this
statement, consistency means the theory never derives `BOT = TOP`.
Given a false closed ordering, a separating observation and
`DIV` send its left side to `TOP` and its right side to
`BOT`. With all true contextual orderings available, this yields
`J ≤ K` and collapses every closed equation. A false equation
supplies a false ordering in at least one direction.

A theory with an unconstrained Boolean constant can have two consistent
extensions that set the constant to opposite values. Each extension has
a model and their union has none. For the full contextual order, every
consistent closed extension has exactly the same derived orderings.
`Derives.consistent_union_of_extensions` proves that taking the union
of two such extensions preserves consistency.
[Checked merge and soundness laws](../Hstar/EGraph/Atlas.lean) ·
[Checked maximality](../Hstar/EGraph/Maximality.lean)

The results use closed `Hstar.Term` inputs and the concrete contextual
denotation. They give bounds on finite record counts
and certificate lengths. Serialized byte counts depend on the store
implementation. Build and replay the module with these commands.

```sh
lake build Hstar.EGraph.ProofComplexity Hstar.EGraph.Maximality
lake env leanchecker Hstar.EGraph.ProofComplexity
lake env leanchecker Hstar.EGraph.Maximality
```
