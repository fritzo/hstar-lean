# Two finite relabelings force substitution

An operation that commutes with just **two** fixed relabelings of its
data must copy one input position. This holds even for arbitrary
mathematical operations on families indexed by completed programs.
It suggests a design test for a proposed Lean representation. Decide
which relabelings should commute on every program, and which laws should
hold only at [observable positions](trace-observers.md).

## The theorem

Consider an index set `X` admitting an injection into the program
completion `D`. Write application by juxtaposition and composition as
`∘`. For an arbitrary operation `F : (X → D) → D`, commuting with
a relabeling `p` means

```text
F (λi. p (x i)) = p (F x)     for every x : X → D.
```

There are two finite programs `push` and `dispatch`, independent of
`X`, for which the two equations are equivalent to

```text
there exists i in X such that F x = x i for every x.
```

See [Relabel.two](../Hstar/Oracle/RelabelTwo.lean). No continuity
assumption is made on `F`. The theorem is about all value assignments,
including inputs that may lack a program implementation. When `X` is
nonempty, one such relabeling cannot suffice. It commutes with itself
and therefore allows applying itself to a fixed input. If the relabeling
is identity, even a constant operation passes. This optimality concerns
the number of relabelings, with no allowance for other tests.

Applying the result separately at every output position gives unique
[reindexing](../Hstar/Oracle/RelabelVector.lean). This explains the
generality of [finite argument substitution](finite-actions.md).

## Why it works

Four simpler probes expose the algebra directly. `S`, `K` and `J`
are substitution, constant formation and nondeterministic join. Write
`I` for identity and `BOT` and `TOP` for least and greatest programs.
Use the Church pair `pair x y k = k x y` with projections `hd` and `tl`.

```text
hd
tl
λz. (hd z) (tl z)
K (pair S (pair K J))
```

* Pair the two inputs of application pointwise. The first three
  commutations give preservation of pointwise application. The seed
  fixes three constant families, hence all finite program constants.
  [Finite separating experiments](../Hstar/Oracle/RelabelDiagonal.lean)
  now force even the constant family at each completed program to be
  fixed. A discrepancy would be observed by a finite program, with
  opposite extreme outputs.
* On countably many positions choose distinct numeral labels `a i`
  and selectors `p i`, with `p i (a j)` equal to `I` for equal
  indices and `BOT` otherwise. Then `F p (F a) = I`. Some
  `F p (a i)` must be nonempty, since applying `F` to those results
  gives `I` too. The corresponding [mask](../Hstar/Oracle/RelabelFocus.lean)
  is supported only at `i` and has nonempty image under `F`. It forces
  every observation of `F x` to agree with that of `x i`.
* At arbitrary cardinality, if two families differ everywhere, choose
  a separating program at each position. The outputs are opposite
  extremes, with a varying orientation. Apply the previous result on
  just two indices to the operation induced by those orientations.
  The two images still differ. Consequently `F x` must equal some
  `x i`, by comparison with its own constant family. Pairing `x` with
  an injective family of labels forces the same `i` for all inputs.
  See [RelabelEmbedding](../Hstar/Oracle/RelabelEmbedding.lean).
* Finally [RelabelCode](../Hstar/Oracle/RelabelCode.lean) generates
  the four probes by composition of two. One pushes a left bit, the
  other changes a left bit to a right bit or, on a right bit, reads
  two more bits and dispatches to one of the four programs. The four
  simpler probes may be preferable for inference.

## Inside the program algebra

For program inputs alone a separate proof gives a similar result.
Write `B f g = f ∘ g` and `C f x y = f y x`. For completed `u`,
check these two equations at `p = push` and `p = dispatch`.

```text
u ∘ (B p) = (B p) ∘ u
```

They hold exactly when `u = C B (u I)`, or equivalently when
`u f = f ∘ r` for a unique `r`. Apply the diagonal argument to
`x ↦ u (K x) z` at each `z`, then use preservation of pointwise
application. See [RelabelCentralizer](../Hstar/Oracle/RelabelCentralizer.lean).
This is a semantic characterization. Its proof uses separation by finite
programs in the completion. Derivability in a Horn theory requires a
separate argument.

## A sharp space cost and an escape

A countdown of positive depth `d` needs at least `d + 1` positions
in a vector whose update commutes with the two relabelings on all
vectors. Suppose `x 0` is fixed, `x 1` differs from it, and the
update takes `x j` to `x (j - 1)` through depth `d`. Start at a
distinguishing coordinate. Following the input-selection map for
`d` steps visits distinct positions. A repetition at times `a < b`
is contradicted by testing on `x (a + 1)`. A shift stopping at the
last position attains the bound on vectors with an initial segment
of `TOP` followed by `BOT`. See [RelabelSharp](../Hstar/Oracle/RelabelSharp.lean).
This counts semantic positions, not equivalence classes or bits.
It imposes no bound on representations using different actions.

One program can have infinitely many positions. Try a list with
default `z`, with empty list `K z` and insertion by pairing.

```text
advance i a t = t i
tail f = f ∘ advance
position 0 = K
position (n + 1) = advance (position n)
```

[Tail](../Hstar/Oracle/FunctionTail.lean) removes the first element
and commutes globally with every output relabeling. Lists of `TOP`
with default `BOT` realize every countdown. At the designated positions
postcomposition maps the entries and the default. [FunctionTailOrbit](../Hstar/Oracle/FunctionTailOrbit.lean)
expresses exactly this law by a single trace equality.

The restriction to positions matters. No injective packing of even
two independent values into a single program can commute globally
with both relabelings acting by ordinary postcomposition. Each program
argument would select one input, and every argument lies above `BOT`.
Monotonicity forces them all to select the same input. This
[collapse](../Hstar/Oracle/RelabelCollapse.lean) leaves open changing
the action on the representation, for instance relabeling a consumer's
arguments instead.

## Review

All names are in `Hstar.Observation.Completion.Relabel`.

```sh
lake build Hstar.Oracle.RelabelCollapse Hstar.Oracle.RelabelSharp \
  Hstar.Oracle.FunctionTailOrbit
```
