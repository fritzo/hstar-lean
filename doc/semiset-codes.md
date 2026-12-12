# Extensional codes from one known spelling

Suppose a prover has a term `x` and later learns that applying the
identity `I` to `x` gives `x`. It can start with the syntax tree for
`x` and add the tree for `I x` when the equality arrives. Neither
spelling needs replacing. Evaluation gives the same result at both
stages. The order here measures how much evidence the prover has about
the class, independently of the order on the values being quoted.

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
classes. `cast_fixed_iff` characterizes fixed points on packed inputs
only. The proof makes no classification claim for arbitrary behaviors.

## Operations on full names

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
identity and composition. Quoting a completed semiset again requires a
choice of language for the next level. The present names classify pure
behaviors. The [canonical alternative](quoting-oracle.md) retains its
existing iterated quotation laws.

## What to store in the prover

An equality graph (e-graph) already gives each represented term a handle
for its equivalence class. Use one unary function from the current object
handle to a code handle. If the types of handles are distinct, the code
handle can be a tagged copy of the object handle. The existing application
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
entire class of its spellings is not recursively enumerable
(`class_not_re`). An ordinary effective forward search can enumerate a
sound proof-relative class. It cannot eventually cover every spelling
of even the identity while staying sound for contextual equality.
The exact expansion theorem uses the comparison oracle. No exception
for the greatest behavior is claimed in either direction.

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
