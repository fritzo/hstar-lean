# The worst cost of a Boolean vector table

For every length `n ≥ 3`, some Boolean vector operation needs at least
`2^(n-1)` **distinct applications**, even with a fixed oracle. Every
operation at this length has a finite implementation using at most
`10 · 2^n + c - 9`, where `c` is the size of a fixed library.
These bounds use identical units. They concern describing arbitrary
functions, not proving theorems about a supplied program.

This points away from compiling the table of answers and towards
[sharing behavior across prefixes and lengths](online-vectors.md).

## Counting with sharing

Each application is counted once, no matter how many parents it has.
Use the three free leaves `S`, `K` and `J` for substitution, constants
and join. Application builds one term from two. The inputs and outputs
are the [Boolean vector names](lean-vectors.md) of length `n`. We ask
for exact outputs on those inputs only. There are `m = 2^n` vectors
and `m^m` operations from vectors to vectors. Since their names are
injective, one completed program can realize at most one operation.
For example `n = 3` already gives 16,777,216 operations.
[VectorCapacity](../Hstar/Oracle/VectorCapacity.lean) checks this
argument for any finite menu of programs.

Allow `k` leaves and `d` shared application cells. Each cell selects two
wires from the `k+d` available. One more wire designates the output.
There are `(k+d)^(2d+1)` descriptions, including unused cells and even
cycles. Any deterministic interpretation of this finite set works for
the lower bound. If `2k ≤ m` and `2d < m`, the base is strictly less
than `m` and the exponent at most `m`. Hence some operation is missed.
[VectorCircuits](../Hstar/Oracle/VectorCircuits.lean) checks the count.
[VectorSharing](../Hstar/Oracle/VectorSharing.lean) assigns every
distinct application in an actual finite term a wire. A root that
unfolds to a finite term has a unique such unfolding.

## Why the upper bound has no extra factor of length

Share the literals for all output suffixes. A literal prepends a Boolean
to an existing literal. For lengths one through `n` this adds at most
`2m - 2` applications above the library. The library `fixedParts`
supplies composition, selectors, list operations and their subterms.
The decision tree needs one application per leaf and at most seven
per fork, so adds at most `8m - 7`. See
[VectorLiterals](../Hstar/Oracle/VectorLiterals.lean) and
[VectorTreeCost](../Hstar/Oracle/VectorTreeCost.lean).

## Where the oracle enters

The order of the quantifiers matters. In
[VectorExponential](../Hstar/Oracle/VectorExponential.lean),
`LeanVec.simultaneous` first fixes **any** decoder from a length and
a finite term to a completed program. This includes advice depending
on the length. Then it selects one Lean family with a difficult row
at **every** length from three onwards. In `costly_extensions`, each
finite initial segment still extends to a total finite program.
The advice must be fixed before selecting the family. Supplying a new
constant for each requested answer would change the question.

The selected family uses classical choice. The result gives no
exponential lower bound for an efficiently specified Lean operation.
It also leaves open whether an oracle helps discover many short proofs
in a growing [equivalence graph](extensional-atlas.md). A single stored class can
admit many descriptions and a single lemma can cover many operations.

## A structured control

The same table compiler can be expensive even for the identity.
Run `lake env lean scripts/vector_sizes.lean` to count distinct
application subterms using ordered pairs of child identifiers.
Each cell below counts one standalone program at the specified length.

| Operation | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Identity | 1 | 62 | 82 | 122 | 202 | 362 | 682 | 1,322 | 2,602 |
| Zero output | 1 | 57 | 63 | 69 | 75 | 81 | 87 | 93 | 99 |
| Counter | 1 | 57 | 74 | 106 | 160 | 266 | 449 | 796 | 1,404 |

The library size `c` is 51. Identity distinguishes all leaves, so
its tree at length eight attains the stated upper bound. Zero output
shares both branches at every fork. The counter shares some, and its
direct [machine implementation](online-vectors.md) costs just 228
distinct applications across **all** lengths. The direct identity
family simply ignores the length and returns the input.

The projection costs 260 and the typed observer 240. Counting together
the two sides of the ordinary typing equation gives 315. Combining
that guard with the projection fixed-point check costs 372 in total.
Adding the counter and the composition program brings the total to
395 through shared subterms. These are reproducible syntax counts,
excluding proofs and equational simplifications.
