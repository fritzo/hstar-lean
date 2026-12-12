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
