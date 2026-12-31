# What a signed comparison buys

For a finite table of kernel requests, **both proof and goal can be
replaced by literals**. [Table.finite_kernel](../Hstar/KernelQuote/FiniteKernel.lean)
proves that one signed comparison then recovers exactly the original
acceptances. The compiler calls Lean to construct the table. It has
no authority on unseen requests.

## The difference between two native queries

Finite literals encode sets of successful questions by joins of projections.
Write `x` for the literal, `BOT` for divergence, `⊔` for join, and
`NLESS a b` for a proved failure of information order. All the letters
`f`, `g` and `h` below stand for ordinary finite programs.
The necessary and sufficient conditions apply on the patterns that
actually occur.

| Target judgment | Exact condition on the desired answers |
| --- | --- |
| [`NLESS (f x) BOT`](../Hstar/KernelQuote/Selection.lean) | Adding successes can never turn a yes into a no |
| [`NLESS (f x) (g x)`](../Hstar/KernelQuote/Classifier.lean) | Identical patterns must give identical answers |
| [`NLESS (f x y) (g x ⊔ h y)`](../Hstar/KernelQuote/Classifier.lean) | Identical pairs of patterns must give identical answers |

The second and third rows use only the [nine convergence laws](quoted-search.md)
plus [two join equations](../Hstar/KernelQuote/Signed.lean).
They distribute application over a join of functions and collapse
`BOT ⊔ BOT` to `BOT`. Each finite test is proved exact for every
sound extension. We never decide a failure by waiting for saturation.

## How it works

Give each listed positive pattern a projection of its own. The left
program emits that projection if all required bits are present. The
right program emits it if any extra bit is present. A failure of order
witnesses a projection on the left that is missing on the right. This
happens exactly at a listed pattern. Both programs are monotone.
The negative comparison makes absence observable.

For a binary table, use **one shared projection per positive pair**.
[Table.both](../Hstar/KernelQuote/Classifier.lean) guards it with the
requirements of both inputs. The right side joins the two excess tests.
[Table.binary](../Hstar/KernelQuote/Classifier.lean) proves the exact
comparison. The positive direction derives failure of order by applying
both sides to the same arguments. It uses convergence on the left and an
actual reduction to divergence on the right.

## Selecting questions

[Table.faithful_iff](../Hstar/KernelQuote/FiniteKernel.lean) turns selection
into two independent separation problems. Keep enough columns that
distinct rows remain distinct, and enough rows that distinct columns
remain distinct. [Table.minimum_spec](../Hstar/KernelQuote/FiniteKernel.lean)
certifies shortest separating **sublists** by exhaustive search.
Repeated positive pairs are removed before constructing the programs.
`Table.literal_equal` proves that two literal rows are derivably equal
exactly when their complete answer vectors agree. This is equality within
one fixed interface. It is not a Lean theorem equating the original terms.

The optimization minimizes the number of selected questions. Total
program size and the number of equivalence classes needed for a proof
are separate costs.
The output programs still grow with the number of positive patterns.
A fixed pair of programs independent of the corpus remains a separate goal.

## Replaying the compiled terms

The [replay](../scripts/kernel_matrix.lean) samples the actual host kernel
and runs the two sides of the generated comparison with a bounded head
evaluator. It probes every possible output projection. An unexpected head
or timeout fails the test. This is a diagnostic, independent of the Lean
proof for arbitrary finite tables.

```sh
lake build Hstar.KernelQuote.FiniteKernel
lake env lean scripts/kernel_matrix.lean
```

All 33 cells agreed in four cases.

| Proofs by goals | Retained questions on proofs and goals | Distinct positive pairs |
| --- | --- | --- |
| 5 by 4 with metadata, binder names, a let and a negative row | 2 and 2 | 2 |
| 3 by 3 diagonal | 2 and 2 | 3 |
| 2 by 1 all negative | 0 and 0 | 0 |
| 1 by 2 all positive | 0 and 0 | 1 |

The diagonal illustrates why signed order matters. With one probe
omitted on each side, one accepted proof and its goal are both represented
by divergence. Testing their pair for success by convergence alone would
force success on every larger input. The signed comparison recovers just
the diagonal.

## Exhaustive small check

Signed recovery admits a shorter column selection on **138 of the 512**
Boolean tables with three rows and three columns. Here we compress
the rows and keep each original column as a separate query. By
`Table.additional`, every such query is recoverable by a convergence
test exactly when the projection reflects inclusion of rows. For signed
tests `Table.signed_criterion` requires only reflection of equality.

| Minimum signed width | Minimum convergence width | Tables |
| --- | --- | --- |
| 0 | 0 | 8 |
| 1 | 1 | 114 |
| 1 | 2 | 54 |
| 2 | 2 | 252 |
| 2 | 3 | 84 |

This exhaustive example illustrates the distinction between the two
criteria. The distribution is synthetic. These counts predict neither
term costs nor throughput in a saturated equivalence graph.

The script also replays all 4,608 comparisons on the generated terms.
The initial diagnostic depth of 2,000 ran out on a synthetic case.
The committed limit of 12,000 covered all cases. To run all masks in
one process, omit both arguments after the filename. These four runs
partition them by residue for a quicker parallel check.

```sh
for k in 0 1 2 3; do
  lake env lean --run scripts/kernel_matrix.lean 4 "$k" &
done
wait
```
