# Polynomial degree under application and composition

Composition preserves polynomial time on words, while unrestricted application raises a separate expressivity problem.

The [trellis construction](trellis.md) gives a simpler composition basis with a sharp degree hierarchy.

Write FP for the total functions on binary words computable in
deterministic polynomial time, including the cost of writing the answer.
Write SKJ for the calculus of substitution S, erasure K and join J.
The two binary operations considered here are application, sending
`f,g` to `f g`, and composition, sending them to `λx. f (g x)`.
Every finite nonempty tree over the chosen generators and operations
is admitted. Program size is fixed when input length varies.

## Composition

Multiplying degree bounds suffices for composition on words. Evaluate the inner function once and pass its
materialized answer to the outer function. If the inner cost plus
shifted output length is bounded by `b(n+1)^l` and the outer by
`a(n+1)^k`, for input length `n` and positive exponent `k`, the
composite has bound

```
(b + a b^k) (n+1)^(l k).
```

Here shifted length means length plus one. The polynomial degrees
multiply. The two claims in [ApplicationDegree](../Hstar/ApplicationDegree.lean),
`Stage.Bound.comp` and `Stage.Realizes.comp`, separately verify the
bound for this evaluation discipline and the Scott word equation for
ordinary combinatory composition. The cost field of a stage is supplied
by the caller. An equality of behaviors alone gives no cost guarantee
for a particular reducer.

**A domain caveat.** Polynomial termination on arbitrary affine data
does not suffice if the result can leave that domain. Take
`D = λx. x x`, and `G = K D`. On an affine input `x`, evaluating
`D x` leaves two copies of an affine term in an affine application.
In ordinary lambda syntax, subsequent affine beta steps strictly shrink
the tree. Also `G x` returns the constant normal form `D`. Yet
`D (G x)` reduces to `D D`, which loops. This example concerns the
termination-only proposal. Neither term is required to return a word.
For compositional bounds we need a common intermediate domain and a
bound on the size of its representation.

### A finite generating family on words

Ten word functions suffice by a construction using finite saturation. The construction
is at the string-function level. Its ten generators need no runtime
program interpreter. They do manipulate encoded finite relations.
The construction uses a polynomial-size spatial array selected by the
composition, so it does not resolve variants forbidding such arrays.

A record consists of a binary word, a height parameter `h`, an alphabet
size `m`, three indices in that alphabet, a set of facts and a ternary
relation on facts. Represent numbers in unary and use length-delimited
lists with unary lengths, including for the binary word. Use canonical
sorted duplicate-free lists for sets. Require `h` at least the word
length plus two, and `m ≥ 6`. Both alphabet copies have labels
`0,...,m-1`. A fact gives a row from 0 through `h`, a site in a ring
of `4h` sites, an alphabet copy (ordinary or intermediate) and a label.
A triple of facts `(u,v,w)` represents the implication that the presence
of both `u` and `v` implies `w`.

The following operations are fixed total maps from words to words. Each
operation expecting a record returns the empty word on malformed input.
This convention is internal to each function. Even a composition in
the wrong order runs in polynomial time.

1. **Initialize** accepts any word. Set `h` to its length plus two,
   `m = 6`, and the three indices to zero. Use an empty relation.
   Seed row zero with the word starting at site `h`, blank elsewhere.
   The first three ordinary labels mean zero, one and blank. The other
   three mean the same symbols with an initial head at site `h`.
   Include the headed blank for the empty word.
2. **Square** replaces `h` by its square and rebuilds the initial
   row from the saved word, clearing the relation and all other facts.
3. **Extend** adds one unused label to each alphabet.
4. **Advance first**, **advance second** and **advance third** are
   three independent rotations of a single index modulo `m`.
5. **Insert left** uses the indices `a,b,c` to insert all triples
   taking ordinary labels `a,b` at the left neighbor and current site
   to intermediate label `c` at the current site, in the same row.
   Insert them at every site of each row strictly below `h`.
6. **Insert right** similarly takes intermediate label `a` at the
   current site and ordinary label `b` at the right neighbor to
   ordinary label `c` at the current site in the next row.
7. **Close** replaces the set of facts by its least superset closed
   under the given implications. Keep every other field unchanged.
8. **Read** scans the last row from site `h` up to the right edge,
   recording ordinary zero or one labels. Stop at the first site
   without a unique ordinary label that is a bit.

There are ten generators because item 4 denotes three. Every numeric
dimension is bounded by the record length. There are at most
`8 h (h+1) m` facts in the universe. Repeated scans of the relation
until no fact is added suffice for Close, even on arbitrary cyclic
relations or inconsistent facts. At most one more scan than the size
of the universe is needed. This also shows why a succinct binary
dimension with no explicit array would need a different analysis.
Close is extensive, monotone and idempotent in the facts for fixed
dimensions and relation. This order is set inclusion, distinct from
the observational order on SKJ terms.

For completeness fix a deterministic polynomial-time transducer.
Represent it on a single tape with an alphabet that includes a symbol
for each possible pair of a tape letter and the head state. A sweep
over a polynomial-length interval can simulate one step of any fixed
number of tracks by reading their head markers and updating their
neighbors on a return sweep. Reserve an origin marker on a track.
Before stopping, copy the answer to consecutive plain bit cells
starting at the origin, put a blank immediately after it, erase any
auxiliary markings there and park the head to the left. Freeze the
halted configuration. These changes take polynomial time.

Each cell's next symbol is a fixed function of its left, central and
right symbols. The triple determines any incoming head, any departing
head and any local write. Extend this rule arbitrarily on triples that
cannot occur. Factor the function into two tables, first pairing the
left and central symbols, then combining that pair with the right
symbol. Extend the alphabets to a common finite size and fill unused
entries arbitrarily. Rotating three indices and inserting a family
of implications realizes every entry of both tables. The composition
listing these operations depends only on the transducer.

Choose enough squarings that `h = (n+2)^(2^j)` bounds the running time
for every input length `n`, where `j` is the number of squarings.
The head starts at site `h` and moves at most one site per step.
It cannot cross the ring boundary during these steps. The initialized
tape fits to its right. Close then Read gives exactly the answer.
There is no counter that cuts off a running program. The number of rows
is a static choice of array size as a function of the input length.

[LocalSaturation](../Hstar/LocalSaturation.lean) proves
`Local.mem_saturate_iff` for arbitrary site sets, neighbor functions,
two local tables, initial rows and heights. Its soundness argument
exhibits the intended rows as a closed model. Induction derives every
ordinary cell in those rows, establishing equality. The proof uses
`Closure.saturate`, the least fixed point of adding the seeds to the
consequences. The finite encoding, the tape simulation and the cost
of the ten functions are paper arguments. Realizing these functions
with costed closed SKJ terms remains open here.

A related finite-generation result is Birget's
[Semigroups and one-way functions](https://arxiv.org/abs/1306.1447).
Its semigroup uses partial, polynomially balanced functions. The
argument above addresses total functions and permits arbitrary
contraction of length.

## Which degree laws are possible?

A hierarchy of levels can grow more slowly than the polynomial exponents it bounds.

For a carrier of programs, write `d(f)` for a natural number associated
to program `f`, and `op(f,x)` for one binary operation.
The following results are in namespace `Hstar.ApplicationDegree`.

* `bounded_iff_levels` characterizes when every bounded square of
  degrees has bounded image under the operation. Exactly then there
  exists a level function with the same bounded sets and
  `level(op(f,x)) ≤ max(level(f),level(x)) + 1`. For the forward
  direction start with threshold zero. Each next threshold covers
  the preceding square's image and exceeds the previous threshold.
  Use the first threshold covering a program's degree. The construction
  need not be effective.
* `escapes` assumes that `d` bounds shifted output length as a polynomial
  exponent with a program-dependent coefficient. Suppose every power
  `(n+1)^k` of shifted length occurs. Above **every** bound on the
  generator degrees there must be two programs within the bound whose
  combination exceeds it. Otherwise that bound is an invariant.
  Thus `diagonal` forces every monotone upper law `L` to satisfy
  `L(n,n) > n` from the generator bound onward.
* `unbounded_increment` needs only one program squaring shifted length
  and a fixed left operand that postcomposes by it. The increase in
  degree from applying that fixed operand is unbounded. Repetition gives
  exponential growth of the required exponent, contradicting any fixed
  additive allowance. For composition use the squaring program itself.
  For application the same argument works if the ordinary composition
  combinator B is available.

This distinguishes the number of levels from the exponent at a level.
A bound of maximum plus one can hold for a reindexed hierarchy even
when it fails for the exponents themselves.

## A limitation of extensive operations

Adding every extensive operation to the affine basis without BOT still leaves sorting out of reach.

Write `u ≤ v` for inclusion of observations. The affine operations are
composition B, exchange C, erasure K and identity I. TOP is the greatest
behavior and BOT is the least. In [Extensive](../Hstar/AffineData/Extensive.lean)
a behavior has `HasAffineLower` if it lies above a term built by
application from B, C, K, I and TOP. All such lower terms remain
observable, proved by a decreasing head reduction with a pending stack.

Application preserves the property by monotonicity. Every extensive
operation lies above I, including all closures. Join J lies above K,
and the universal pair combinator A lies above the pair of identities,
which is affine. Thus all these operations can be added at once, with
unrestricted application. Composition is also covered because B is
available.

`HasAffineLower.no_split` shows that after some all-true prefix, two
suffixes cannot force opposite Boolean answers. The terminating lower
term must still respond to the second argument when it lies below the
false selector. This follows from head sequentiality. The affine
bounded-lookahead theorem then prevents a true selector on another
extension. Reading the first output bit gives `HasAffineLower.no_sort`.
Even sorting, a linear-time string function, is impossible in this
family. This is an obstruction to expressivity independent of cost.
The stand-alone BOT generator fails the hypothesis. Arbitrary extra
generators such as a restricted duplicator must be checked separately.

## Deterministic finite casts

Three casts admit deterministic reduction on finite normal trees.

[FiniteCastReduction](../Hstar/FiniteCastReduction.lean) implements
three functions returning a single tag for any closed finite Böhm tree,
including trees containing joins. The tags denote BOT, TOP, identity
or either Boolean selector. The theorems `reduceDiv_eq`,
`reduceSemi_eq` and `reduceBool_eq` identify the result exactly with
the casts DIV, SEMI and BOOL in the observation model.

DIV checks for bottom. SEMI additionally compares against identity.
For BOOL test whether applying the input twice to the same variable
as its two arguments lies below that variable. This is equivalent to
lying below join. Within that bound, strictness in each coordinate
identifies the corresponding selector after repair. A nonbottom
ambiguity raises TOP. These algorithms inspect finite syntax and need
no nondeterministic evaluation. They do not provide a polynomial-time
normalizer for general programs or a deterministic reducer for A.

## Review

These commands check the Lean results and their dependencies.

```sh
lake build Hstar.ApplicationDegree Hstar.LocalSaturation Hstar.AffineData.Extensive Hstar.FiniteCastReduction
lake test
```
