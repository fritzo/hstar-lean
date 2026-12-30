# Sixteen clauses over a program algebra

Full second-order derivations translate using explicit equations for
programs and sixteen clauses for entailment. The statement
[`Sequent.full`](../Hstar/Oracle/SequentCalculus.lean) is parametric
in the algebra. Each index consists of one natural number and one element
of that algebra. The proof works with opaque program operations.
There is no recursive inspection of a formula in the target rules.

Names here are relative to `Hstar.Observation.Completion.Reflection`.
The [previous reduction](horn-reflection.md) gives the intuition for
the data rules and the interpretation of a sequent.

## What changed

Two pairs of clauses each became one clause. Write `p <= q` for
entailment, `~p` for negation, `(n,f)` for a cell of rank `n` with
body `f`, and `eq(x,y)` for the equation between programs `x,y`
applied to a common environment.

```
=> ~~(0,f) <= (0,f)
=> p <= eq(x,x)
```

The first replaces the two directions of separation. The challenge
rules already imply stability above zero. The second yields both the
diagonal and weakening to the true query. The remaining clauses are
the six preorder, substitution and meet rules, the two challenge rules,
one contextual replacement rule, and the five data and existence rules.
The inference count excludes program equations and rank operations.

## The required equations

The [frame](../Hstar/Oracle/SequentFrame.lean) is a combinatory
algebra for environment substitution. Pairing and composition obey
the usual projection, identity, associativity, distribution and
constant equations. One operation abstracts the first slot of a
pair. Writing `unc f e x = f (pair x e)`, the compiler needs only
substitution under this operation and its application to the two
fields of an environment. Constant functions also discard a
pointwise argument.

The [recursion interface](../Hstar/Oracle/SequentLanguage.lean)
requires a separating tag, a left inverse, the successor equation for
the predecessor graph, and the two fold equations. The two arithmetic
operations are defined folds. The transfer proof needs no seed equation
for the predecessor. At the seed its desired conclusion is already
available from the base hypothesis. Soundness of totality still needs
the actual graph to be well founded.

## Conjunction without a datatype

The binary program combining two results depends only on their ranks.
Pointwise application therefore commutes with substitution by the
ordinary distribution law. [`Merge.merge_at`](../Hstar/Oracle/MergeLevels.lean)
constructs it from finite terms. Its output rank is the larger input
rank. Raising the lower side uses order separation at zero and ordinary
composition at every higher level.

The only delicate case is conjunction of two rank-one exclusions.
An opposing witness has to solve **either** of two equations.
[`Merge.either`](../Hstar/Oracle/MergeSwitch.lean) uses two arbitrary
behaviors `p,q` as masks. Write `BOT` and `TOP` for the least and
greatest behaviors. The program `DIV` fixes `BOT` and takes every other
behavior to `TOP`. Write `+` for join. To express `a = b` or `c = d`,
ask for one solution of three simultaneous equations.

```
p (DIV q) = BOT
DIV p + a = DIV p + b
DIV q + c = DIV q + d
```

If `q` differs from `BOT`, then `p TOP = BOT`, forcing `p = BOT` by
monotonicity and extensionality. At least one equation remains visible.
Conversely the pairs `(BOT,TOP)` and `(I,BOT)`, where `I` is identity,
expose either branch. The implementation masks whole equation results
before projection. Both branches share the challenge input. No mask
needs a well-formedness test.

At the next rank a product of two independent challenges interchanges
conjunction and disjunction. Doing it twice gives a recurrence from
rank `n` to rank `n+2`. Ranks are still external indices in this
result. Efficiently presenting these operations to a bounded search is
a separate question.

```sh
lake build Hstar.Oracle.SequentCalculus Hstar.Oracle.MergeLevels
lake env leanchecker Hstar.Oracle.SequentCalculus Hstar.Oracle.MergeLevels
lake test
```

The [finite instance](finite-sequents.md) supplies the required
equations and independently checks semantics and derivability.
