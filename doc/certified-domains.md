# Certified equality on a carrier

One equation on two members characterizes a certificate. One equation
in a single input defines a certified carrier for any choice of two
program parameters. The results below live in
`Hstar.Observation.Completion.Diagonal`.

Write $D$ for a set of completed values, $s$ for a comparison program,
$I$ for identity, `BOT` for the least value and `TOP` for the greatest.
Juxtaposition denotes application, $\circ$ denotes composition, and
$\sqcup$ denotes join in the observation order $\leq$.
The box of $x$ is the program $B_x$ with $B_x f=f x$.
A finite program means the denotation of a closed `Term`.

## Checking a given carrier

A certificate returns $I$ on equal inputs and `BOT` on distinct inputs
from $D$. Its behavior outside $D$ is unrestricted. Put
$R(x,y)=(s\,x\,y)\circ B_y$.
[DiagonalEquation](../Hstar/Oracle/DiagonalEquation.lean) proves
`certified_iff_join`,

$$
  \operatorname{Certified}(D,s)
  \iff
  \forall x,y\in D,\quad R(x,y)\sqcup R(x,x)=B_x.
$$

Taking $y=x$ and applying both sides to constant programs gives the
diagonal identity. When $y\not\leq x$, an observation giving `TOP` at
$y$ and `BOT` at $x$ forces $s\,x\,y$ to be `BOT`. Monotonicity
and the diagonal identity then exclude distinct comparable members.

If $e$ enumerates $D$, meaning $e f=\bigvee_{y\in D} f y$ for every
completed callback $f$, `certified_iff_select` gives the equivalent
unary test $\operatorname{select}(e,s\,x)=B_x$ for every $x\in D$.
Selection means $\operatorname{select}(e,p)f=e(\lambda y.\,p\,y\,(f\,y))$.

## Defining a carrier without prior checks

Every pair $e,s$ of completed programs defines a carrier certified by $s$.
[DiagonalDomain](../Hstar/Oracle/DiagonalDomain.lean) gives
`domain_certified` for

$$
  \operatorname{Domain}(e,s)
  =\{x\mid B_x\leq e,\quad \operatorname{select}(e,s\,x)=B_x\}.
$$

The bound $e$ can be arbitrary. For a member $x$, the two conditions
give $s\,x\,x\leq I$. To see equality, take a callback returning a value
$u$ below or at $x$, and `TOP` elsewhere. Replacing $u$ by
$s\,x\,x\,u$ leaves the argument of $e$ unchanged. Indeed, for
$y\leq x$, composition of the two maps $s\,x\,y\leq s\,x\,x\leq I$
is their meet. Reading both callbacks at $x$ gives $u=s\,x\,x\,u$.
Now apply the binary criterion.

Conversely, if $s$ certifies $D$, its exact enumeration $e$ gives
$D=\operatorname{Domain}(e,s)$ by `domain_eq`.
[DiagonalSyntax](../Hstar/Oracle/DiagonalSyntax.lean) compiles the two
conditions into equality of the pairs
$(e\sqcup B_x,\operatorname{select}(e,s\,x))$ and $(e,B_x)$.
The finite terms `left e t` and `right e` give a certified equation for
all choices of finite syntax $e,t$. The bound matters.
[DiagonalExamples](../Hstar/Oracle/DiagonalExamples.lean) gives finite
programs for which the selection equality alone accepts every completed
input. One program pairs the input with the callback answer. The other
reads the input from a first call and supplies it to a second call.

## Which carriers qualify?

Completed certificates are equivalent to both individual finite
selectors and arbitrary completed tables. A selector for $x$ returns
$I$ there and `BOT` everywhere else on $D$. A table realizes a given
function from $D$ to completed values by one completed program.
See `exists_iff_tables` in
[DiagonalSelectors](../Hstar/Oracle/DiagonalSelectors.lean) and
`exists_iff_finite_selectors` in
[DiagonalPointwise](../Hstar/Oracle/DiagonalPointwise.lean).
Even a point with no finite name has a finite selector when it has a
completed one. Take a finite lower approximation that still succeeds,
then use `MaskStream.check` to send a nonzero value below identity to
identity. On finite carriers, `finite_uniform` combines the selectors
into a finite certificate.

Two examples separate weaker conditions. Here `DIV` sends
`BOT` to itself and every other input to `TOP`.

* The pairs `(TOP, BOT)` and `(BOT, TOP)` are isolated by projection.
  [DiagonalBoundary](../Hstar/Oracle/DiagonalBoundary.lean) proves that
  no binary program can give nonzero answers on both repeated
  inputs and bottom on both mixed inputs.
* The pairs `(DIV, BOT)` and `(BOT, DIV)` admit a finite detector with
  `DIV` on the diagonal and `BOT` off it. These answers satisfy both
  strictness and agreement on observations. There is no completed
  certificate. [DiagonalDemand](../Hstar/Oracle/DiagonalDemand.lean)
  proves `strict_div`. If a completed program sends `BOT` to `BOT`
  and `DIV` to a value below identity, it sends `DIV` to `BOT`.
  [DiagonalDetection](../Hstar/Oracle/DiagonalDetection.lean) applies
  this to a proposed selector for the second pair.

[DiagonalStrict](../Hstar/Oracle/DiagonalStrict.lean) characterizes the
weaker requirement obtained by replacing the diagonal identity by
non-bottom and keeping the other equations. By `strict_iff_isolation`
each point must be individually isolatable with a value different from
both `BOT` and `TOP`. Equivalently, each has a finite selector returning
`DIV` at the chosen point.

## Finite programs

Polynomial datatypes admit explicit finite certificates from their
decoders. [DiagonalPolynomial](../Hstar/Oracle/DiagonalPolynomial.lean)
constructs `program a dec` from a shape `a` and a decoder `dec`.
The assumption of `polynomial` is `a.Checks f dec`, the usual round trip
on constructor inputs for a finite constructor `f`. The theorem
`callback` instead uses a generated carrier and the corresponding
callback check. Neither needs a nonempty or infinite carrier. The equation in
`polynomial_guard` recognizes the generated carrier on *all* inputs.

For an injective finite program on a source with a finite certificate
and a finite enumerator, the image has a finite certificate exactly
when the program has a finite left inverse there. See `finite_image`
in [DiagonalImage](../Hstar/Oracle/DiagonalImage.lean). In particular,
`index_iff` in [DiagonalIndex](../Hstar/Oracle/DiagonalIndex.lean)
says a computable sequence of term names with distinct values admits
finite comparison exactly when a finite program recovers each Scott index.

[DiagonalSearch](../Hstar/Oracle/DiagonalSearch.lean) exhibits the gap
on an infinite carrier. The sequence `Rows.names` has primitive recursive
syntax indices and distinct values. Each point has an individual finite
selector and the carrier has a finite callback enumerator. The proof uses chosen finite names for
fixed constants. Every
finite binary detector fails. For candidate number $i$, include a tagged
constant true stream. If the candidate succeeds on that pair of equal
inputs, finite observation forces it to succeed also against some
alternative stream ending in false. A bounded check of the first
successful search witness includes one such alternative. Testing its
last bit separates the two points individually. Unused search indices
receive distinct tags. The theorem `no_finite_uniform` gives
such a carrier with a completed certificate. For any prescribed sequence
of completed candidates, `beyond_sequence` in
[DiagonalUniform](../Hstar/Oracle/DiagonalUniform.lean) gives a carrier
defeating them all. This last construction makes no computability claim
about its enumeration.
