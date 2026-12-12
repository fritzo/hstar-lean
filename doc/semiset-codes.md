# Extensional codes from one known spelling

An E-graph represents a congruence on terms. Each E-class groups the
terms the prover has established equal.

Suppose a prover has a term `x` and later learns that applying the
identity `I` to `x` gives `x`. It can start with the syntax tree for
`x` and add the tree for `I x` when the equality arrives. Neither
spelling needs replacing. Evaluation gives the same result at both
stages. The order here measures how much evidence the prover has about
the E-class of `x`, independently of the order on the values being quoted.

| Question | Representation worth using | Main limitation |
| --- | --- | --- |
| What can the prover use now? | [Unary handles in an E-graph](#what-to-store-in-the-prover) | Different handles can still merge. |
| What would all correct spellings mean? | [Saturated semisets](#finite-program-and-exact-meaning) | Exact saturation uses the comparison oracle. |
| What if only an inequality is known? | [Two order queries](#two-policies-for-information-that-has-not-settled) | Recovering equality requires both directions. |
| How can a code itself be quoted? | [Programs indexed by the original spelling](#repeated-quotation-with-a-unary-index) | The depth and generated program family are fixed. |

## What gets joined

Write `quote t` for the free Scott encoding of a closed syntax tree
`t`, and `box q` for the function sending a consumer `f` to `f q`.
A semiset is a join of boxes. The empty join is bottom. In
[`Semiset.lean`](../Hstar/Oracle/Semiset.lean), `pack S` joins
`box (quote t)` for the trees `t` in the set `S`, in the completed
observation order. `name x` packs all trees whose pure behavior is `x`.

- `Semiset.consume` passes one whole tree at a time to any completed
  consumer and joins the results. If the consumer uses its argument
  twice, both occurrences receive the same tree. Joining the raw trees
  before calling the consumer would require the consumer to preserve joins.
- `Semiset.contains` tests exact syntax membership. Consequently
  `Semiset.pack_le_iff` identifies the order on these semisets with
  inclusion, and `Semiset.name_le_iff` identifies comparison of full
  names with equality of the named behaviors.
- The external function `name` cannot be monotone on behaviors. Bottom
  lies below the greatest behavior and their names are incomparable.
  The internal expansion program takes a **syntax tree** as input.

This uses the boxed representation of [dissertation section 3.7](references/obermeyer-2009-automated-equational-reasoning.txt#L3212)
and the distinction between an equality theory and its eventual ideal
in [section 5.2](references/obermeyer-2009-automated-equational-reasoning.txt#L5333).
The construction below specifies saturation separately from rejection
of incompatible alternatives.

## Finite program and exact meaning

[`Saturation.lean`](../Hstar/Oracle/Saturation.lean) defines a single
finite program `Semiset.expand` using the comparison oracle `QLESS`.
For a seed tree `t` it emits the boxed seed unconditionally. It enumerates
candidate trees `u` using the pure enumerator `each`. It emits a candidate
when both comparisons between the behaviors of `t` and `u` succeed.
Each right operand is wrapped in a constant function because the oracle
passes itself to the program on the right.

`grow_stage` identifies exactly the output at every finite comparison
table, including the empty table. `expand_spec` gives the same formula
for arbitrary tables. `expand_name` gives the exact name at the final
table. This proves a finite implementation in the oracle calculus.
Enumerating all syntax is a specification of the limit and may be costly.

[`SemisetClosure.lean`](../Hstar/Oracle/SemisetClosure.lean) applies the
expansion program to each member. Taking the least closure of this step
gives a global closure (`cast_isClosure`). For any oracle term denoting
a packed set of trees, `cast_spec` shows that one step already gives the
exact union of their equivalence classes. A mixed set retains multiple
equivalence classes. `cast_fixed_iff` characterizes fixed points on packed inputs
only. The proof makes no classification claim for arbitrary behaviors.

## Operations on full names

Among packed candidates, [three sequents](quotation-sequents.md#what-the-laws-determine)
characterize full names. The crucial operation expands every application
result. The [partial interface](#when-one-representative-suffices) can
instead retain one output spelling when clients respect equality.

[`SemisetOperations.lean`](../Hstar/Oracle/SemisetOperations.lean)
proves the following equations for arbitrary oracle terms denoting full
names. The symbols `f` and `x` below range over pure behaviors.

| Operation | Result | Theorem in `Hstar.Semiset` |
| --- | --- | --- |
| Evaluate the name of `x` | The embedding of `x` | `eval_spec` |
| Apply the name of `f` to the name of `x` | The name of `f x` | `qapp_spec` |
| Compare two names | The original stratified comparison verdict | `compareCode_spec` |

Application constructs a syntax tree and expands it again. Without that
last step, applying the identity to a leaf could only produce application
trees, missing the leaf itself. `qapp_identity` and `qapp_comp` check
identity and composition. [Repeated quotation](#repeated-quotation-with-a-unary-index)
uses programs with an oracle input.

## What to store in the prover

Use one unary function from an E-class identifier to a code handle.
The code handle can be a tagged copy of the identifier. The existing application
index supplies the operands and result of a known application. An
additional table listing every pair of equivalent spellings is unnecessary.

[`CodeIndex.lean`](../Hstar/Oracle/CodeIndex.lean) models a partial
lookup. `Index.value` gives the semantic interpretation used in the
soundness proof. The implementation need not compute it. `Index.view`
is the mathematical inverse image of one handle, packed as a semiset.
The following statements separate the current view from the ideal name.

- One successful lookup suffices for `eval_view` and `cast_view`.
  Evaluation gives the underlying pure behavior. Ideal saturation gives
  its full name. `application` uses a single witnessed application.
- `view_mono` handles insertions and merges. With merges alone,
  `merge_view` proves that the new view is exactly the join of the old
  views redirected to that handle.
- `limit_iff` gives the exact completeness condition for any sequence
  of sound views tracking the same behavior. Each spelling has to
  appear at some stage. Soundness alone does not imply this condition.

### Forward generation and lookup agree

[`EGraph.lean`](../Hstar/Oracle/EGraph.lean) gives a concrete
read-only interface to an E-graph. Its keys identify E-classes. It exposes
three leaf keys for the primitive combinators
`S`, `K` and `J`, plus a partial application table. A quotation handle is
a tagged key. Given two handles, `EGraph.quotedApp` performs one lookup
in the existing application table and tags the result. Missing entries
remain unknown. `quotedApp_spec` relates this operation to looking up
the full application tree.

For a forward-chaining implementation, let `q(i)` tag object key `i`
and let `app(i,j) = k` be an existing application fact. The following
are ways to use that same fact, with `i`, `j` and `k` ranging over keys.

| Event | Consequence |
| --- | --- |
| Learn `app(i,j) = k` | Quoted application of `q(i)` to `q(j)` returns `q(k)`. |
| Redirect key `i` to `k` in a merge | Redirect `q(i)` to `q(k)` and preserve the application table entries modulo redirection. |
| Request evaluation of a live `q(i)` | Return `i`. |
| Learn that `i` lies below `j` | Keep the order fact. This alone gives no reason to order or merge their codes. |

This describes a use of the checked E-graph interface. A production
prover still needs a policy for allocating keys and maintaining
congruence when redirected entries collide.

In a finite E-graph each E-class describes a regular tree language,
the set of finite trees that resolve to its key.
There are two ways to obtain this set.

1. Look up a supplied tree from the leaves to the root.
2. Start with an empty language for each E-class. In each round insert
   the leaves. For each application table entry, form trees from the two
   input languages of the preceding round.
   Collect all such trees in the resulting E-class.

`EGraph.stage_iff` proves that round `n` gives exactly the recognized
trees of depth less than `n`, counting a leaf as depth zero.
`stage_finite` and `stage_limit` prove that these finite sets of
spellings exhaust the view. A prover can keep the E-graph compressed.
The forward construction specifies its semantics. `extends_of_entries`
reduces preservation of all spellings under updates to checking the
three leaf keys and the old application table entries.

The checked example uses five E-classes for `S`, `K`, `J`, `S K` and
`I = S K K`. Applying the identity key to any key returns that key.
Thus `I` and `I I` belong to the same E-class. Every pair of identity
spellings forms another identity spelling by application, squaring
the family size in one round. `EGraph.Example.many_spellings` proves
a lower bound of `2^(2^n)` trees of depth at most `n + 3` at this
single E-class. At depth seven this is 65,536 trees. This is a count of
represented alternatives, with no runtime or memory benchmark implied.

`EGraph.missing_spelling` gives a complementary bound. Every finite
sound E-graph misses some spelling of **each** behavior. Choose a
behavior `y` absent from the E-graph. The constant function combinator
`K` satisfies `K x y = x`, yet looking up this tree requires a key
for `y`. Cycles do not remove this obstruction.

### A hard limit on local growth

[`SemisetLimit.lean`](../Hstar/Oracle/SemisetLimit.lean) shows that
`pack S` has a pure realizer exactly when `S` is recursively enumerable,
meaning that an ordinary algorithm can list its members (`pack_pure_iff`).
For a set defined by a property of denotations this forces the property
to be upward closed (`upward_of_pure`). Suppose the property holds at
`x` and `x` lies below `y`. Construct a self-referential term that
returns `x` joined with `y` if its own syntax is listed, and just `x`
otherwise. If absent it denotes `x`, forcing it to be listed. When
listed it denotes `y`, proving the property there.

Consequently, for **every behavior other than the greatest one** the
full set of its spellings is not recursively enumerable
(`class_not_re`). An ordinary effective forward search can enumerate a
sound E-class. It cannot eventually cover every spelling
of even the identity while staying sound for contextual equality.
The exact expansion theorem uses the comparison oracle. The argument
leaves open whether the spellings of the greatest behavior are
recursively enumerable.

## Approximation and representative independence

There are two ways to make progress with an incomplete E-class. Grow
the set of known spellings, or prove that a particular computation
already gives the right answer on any one of them. See the [sequent programme](quotation-sequents.md) for how
to turn the results into inference rules.

### When one representative suffices

Write `[t]` for the pure behavior of tree `t`. A completed consumer
`f` is **extensional on spellings** if `[t] = [u]` implies
`f (quote t) = f (quote u)`. Here application implicitly embeds free
codes into the completion. This is the usual obligation for defining
a function on a quotient by choosing a representative.

In [SemisetConsumer.lean](../Hstar/Oracle/SemisetConsumer.lean),
`extensional_iff` proves the following equivalent specification.
For every behavior `x` and every nonempty set `S` of trees denoting `x`,

```text
(pack S) f = (name x) f.
```

For the forward direction use `Semiset.consume` on both sides. Each
join has at least one summand and all summands have the same value.
For the converse compare the two singletons through their common full
name. The empty semiset would always return bottom. The exact membership
test `Semiset.contains` can distinguish two equivalent spellings and
therefore fails the hypothesis for such a pair.

Even mixed and empty samples have an exact comparison criterion.
By `consumer_le_iff`, every extensional consumer returns a result on
`S` below its result on `T` exactly when `saturate S` is included in
`saturate T`. One fixed consumer witnesses every failure of inclusion.
The program `expand` sends each spelling to its full name, so consuming
a sample this way returns its packed saturation. This proof uses the
true oracle as a separator. The criterion applies even to sets with no
assumed program enumerating them.

For computations returning codes, `bind S k` collects the spellings in
`k t` for all trees `t` in `S`. When a consumer realizes these outputs
on free codes, `consume_bind` proves that applying the packed input to
it realizes the union exactly. By `bind_mono` comparison after saturation
is preserved when the continuations preserve it on equivalent inputs.
Thus intermediate sets can have different spellings. For example,
`Represents.apply` constructs a sound nonempty sample for application by
pairing input spellings, with no intermediate oracle calls.

`Index.consume_view` specializes the criterion to a witnessed E-class.
`binary_partial` allows independent samples in the two argument positions.
`compare_partial` gives the exact comparison verdict for represented
samples at the true oracle. An incomplete table can have answered a
query for one spelling alone. For pure tests,
[`Subtesting.subtest_partial`](quoting-oracle.md#checking-subtests-with-one-oracle)
likewise works on nonempty sound samples, including when one passing
input exposes an error and another exposes a failure.

Use `enum_map`, `enum_map2`, `enum_filter` and `enum_bind` in
`../pomagma-private/pomagma/examples/skj_test.py` and `test_enum_ops`
in `skja_test.py` as examples of the programming idiom. Check which
maps and predicates respect the quotient. Applying one consumer twice
to its bound spelling shares that choice. Traversing the same semiset
twice as in `enum_map2` permits two independent choices.

### Learning from a growing theory

Let `R n` be an increasing sequence of sound subsets of the true
comparison table `Q = QLess.qlessTable`. A query `(t, K u)` asks if
`[t] <= [u]`, where `K u` ignores the oracle. For seed `t`,
`neighbors (R n) t` includes the seed and every tree for which both
directions have arrived. In [SemisetLearning.lean](../Hstar/Oracle/SemisetLearning.lean),
`expand_limit_iff` proves the exact limit

```text
supremum over n of pack (neighbors (R n) t) = name [t]
```

under the weaker assumption that for each equivalent tree other than
the seed, each direction eventually arrives. Take the later of the
two stages to get a shared witness. This coverage is also necessary
for this particular construction by `pack_le_iff`. Coverage of all
of `Q` suffices but supplies much more than pure equality requires.
The statement uses the finite program `expand` directly via `expand_spec`.
By `consume_stage` a **fixed** extensional consumer already gives the
full result at every sound stage, including the empty table. A consumer
whose own meaning varies with the stage needs a separate argument.

For an E-graph, replace direct table entries by derivations. Let
`A n` be growing sound axiom sets and `Cl` the least closure under a
fixed collection of finitary ground inference rules.
[`Forward.derives_iUnion`](../Hstar/Oracle/ForwardLearning.lean) proves

```text
Cl (union over n of A n) = union over n of Cl (A n).
```

The proof takes a common stage for the finitely many premises of
each inference. `Derives.sound` establishes soundness given true axioms
and validity of each rule in the model. These are normalized forward
rules. Completeness for all logical consequences of a disjunctive
source sequent is a separate question.

`Forward.Fair` allows delayed insertion of each supplied axiom and
delayed firing of each enabled instance. Facts must persist.
`Fair.eventually` proves that such a run realizes every finite proof.
For `Index.fair_limit` the ground facts are equations witnessed by
successful lookups at the same E-class identifier. A reflexive fact
therefore also witnesses insertion. `Index.known_mono` transports these
facts through redirections, even if every identifier changes.

Assume the seed is present throughout and the combined theory derives
all its true equalities. Then the supremum of the tracked E-class views
is exactly its full name. The theorem assumes sound indices and fairness.
It neither constructs a scheduler nor assumes a fixed finite E-graph
can achieve this coverage. Indeed `EGraph.missing_spelling` rules out
coverage in any one finite sound E-graph.

This is learning **relative to a supplied stream of truths**. Mere
consistency does not ensure soundness in the intended model. Mere
countability does not make the stream computable. An effective stream
with effective inference and permanent sound merges would enumerate
the resulting spellings, so `class_not_re` still applies. A different
learning question allows revisable guesses that eventually stabilize
for each pair. Keep such guesses out of permanent merges. The
universal-then-existential observation criterion
`denote_eq_iff_sameObservations` in
[QLessCertificates.lean](../Hstar/Oracle/QLessCertificates.lean)
is a starting point for investigating what extra information this needs.

## Two policies for information that has not settled

**Retain alternatives or reject a witnessed conflict.**
[`SemisetCheck.lean`](../Hstar/Oracle/SemisetCheck.lean) adds an
optional second closure `checked`. It compares two independently chosen
members of the same semiset. Inequivalence of pure terms is arithmetical,
so a separate positive comparison query can witness it. This query is
chosen by existence. An ordinary prover can instead use proved
inequalities and leave unresolved pairs alone. Two distinct current
handles alone do not prove inequivalence.

On every represented packed input, `checked_spec` gives exactly the
greatest behavior if some pair has unequal denotations, and ordinary
saturation otherwise. The empty input stays empty. By `checked_nonempty`
a nonempty consistent input becomes the full name of any of its members.
This gives the dissertation's rejection policy on semisets of complete
trees. The earlier obstruction to classifying all closure fixed points
still matters outside that domain.

**Keep one-sided information.**
[`OrderCode.lean`](../Hstar/Oracle/OrderCode.lean) represents a behavior
by two sets of syntax trees, those known below it and those known above
it. An order-aware prover can query its existing order index in either
direction. `probe_stage` checks each lookup against an arbitrary comparison
table. The lower set alone suffices for evaluation at the ideal limit.
The two sets together give incomparable names for distinct behaviors
(`bounds_le_iff`). Intersect the two sets of trees and include the seed
to recover the equality view at each stage (`staged_bounds`).

The order of operations matters. By `pack_inf_counterexample`, even the
disjoint singleton sets containing the primitive combinators `S` and
`K` have packed representations with a nonbottom common lower bound,
the box containing bottom. Intersecting the completed values would retain
that extra partial observation. Query both directions on the **same**
tree before emitting it.

## Repeated quotation with a unary index

A full name usually has no pure syntax tree of its own. Instead,
[`QuotationLevels.lean`](../Hstar/Oracle/QuotationLevels.lean) keeps
the **original spelling** as the index at every level. Level zero is
the ordinary semiset name. For each spelling at the next level we
box the syntax of a program taking the comparison oracle as its
argument. The program expands the original seed and renders the
preceding level. `program_spec` proves that each generated program
alone suffices to reconstruct that whole level.

- Raising the level is a pure transformation at a statically known
  depth. It reads the original tree from the generated syntax and
  constructs the next program. `raiseLevel_partial` works on every
  partial set of spellings, including the empty set.
- `viewAt_le_iff` preserves and reflects inclusion of spelling sets.
  `lookup_level` reduces membership at **every** level to a lookup of
  the original tree at the original key. The theorem concerns generated
  programs. It does not classify arbitrary programs with equal results.
- Lowering executes the programs with the oracle. By `lowerLevel_eClass`
  any nonempty E-class in a sound E-graph, when supplied as a represented
  higher view, reconstructs the full preceding level. Lowering can
  therefore add information to a partial view. The two round trips
  `lower_raise` and `raise_lower` are equalities on full names.

This is a family indexed by quotation depth. The proofs use Lean's
choice of pure syntax for fixed helper behaviors at each depth.
There is no claim here of a uniform extractor from arbitrary completed
values, of closure under all equivalent oracle programs, or of all
the dissertation's comonad laws on arbitrary inputs.

## Review

Run `lake test` for the library, pinned theorem statements, axiom
reports, lint checks, imports and module index. After `lake build`,
the following replays the new proofs and their imports in the kernel.

```sh
for module in SemisetCheck OrderCode SemisetLimit QuotationLevels \
  SemisetLearning ForwardLearning QuotationCharacterization QLessContinuity QLessSupport QLessFusion
do
  LEAN_NUM_THREADS=2 lake env leanchecker --fresh "Hstar.Oracle.$module" || exit 1
done
```
