# Semantic induction and covariant reflection

In `Hstar.Observation.Completion`, **one fixed pure transition suffices**.
Its completed accessible semiset, a recursive universal test, and the
closures completing their proof fields all define exactly the values with
lightface coanalytic pure lower diagrams. They have different algebraic laws.

## The rule

For completed F and G take the least X closed under the following rule,
quantifying over all completed y.

```text
F y <= G X   implies   y <= X
```

[Residual](../Hstar/Oracle/Residual.lean) proves `covariantSup_eq`, the
fixed point equation W = R_F(G W). If F preserves BOT and binary joins,
`Additive.adjunction` makes R_F the right adjoint of F. Indeed the pure
solutions below a bound form a directed family, and their join covers
every completed solution. Thus `Additive.reflect` gives

```text
y <= W   iff   F y <= G W
F W <= G W
```

The equivalence also transports failed inequalities. Leastness still
matters. For G = I, TOP always satisfies the equivalence.
`no_uniform_rule` concerns variation in F. In the bound X, R_I is the
identity, while `div_residual_discontinuous` gives a directed
counterexample for R_DIV.

For pure F and G, [Profile](../Hstar/Oracle/Profile.lean) proves
`covariantSup_coanalytic` for positive finite observations of pure programs
given W, including duplication. The program and observation stack may vary
primitive recursively. Quantify over raw sets of stack indices, interpreting
each as the join of the pure profiles it contains. This covers every
completion element. Rule closure is arithmetic relative to the set since
it suffices to check pure y. A positive experiment succeeds at W iff it
succeeds at every closed bound. `Decides.hyper` applies the two selector
observations to any total Boolean implementation.

## Two Horn clauses determine the least solution

For fixed completed F and G, two rules uniquely specify W = covariantSup F G
inside the completion. Write `<=` for observation order, juxtaposition for
application, and `o` for composition. Here additive means preserving both
BOT (the empty join) and binary joins. All variables range over the completion.

```text
F y <= G W          additive h    h <= k o F    k o G <= h
----------          --------------------------------------
  y <= W                            h W = BOT
```

The first rule gives closure. The second gives leastness by excluding
persistent failures. Neither F nor G needs to be additive. See
[`covariantSup_horn_iff`](../Hstar/Oracle/Induction.lean).

**Soundness.** The kernel of h consists of the values it sends to BOT.
By `Additive.adjunction` it has a greatest member z. If F y <= G z,
then h y <= k (F y) <= k (G z) <= h z = BOT. Thus y <= z, so z is
closed under the first rule. The least solution lies below z.

**Completeness.** Each completed bound b has an additive test
`annihilator b` which returns BOT on inputs below b and TOP elsewhere.
A missing trace supplies a finite argument stack that separates the input
from b. Apply the stack, then DIV (which sends every nonbottom result to
TOP). Joining all tests that vanish on b gives the desired test. For the
true least solution u take h = annihilator u and k = annihilator (G u).
Closure of u gives h <= k o F, and monotonicity gives k o G <= h.
The second rule now forces W <= u. The construction of the tests is
external and depends contravariantly on the bound.

**One-variable versions.** For G = I (identity) the second rule reduces to

```text
additive h    h <= h o F
------------------------
        h W = BOT
```

This is `inductiveSup_test_iff`. For instance, at F = I every W satisfies
the first clause, while h = I forces W = BOT. More generally if F is
additive, `Additive.test_iff` allows arbitrary G and the second clause
can instead use just k. From additivity of k and k o G <= k o F infer
k (F W) = BOT.

**Limit of pure tests.** [`Reach.pure_tests_incomplete`](../Hstar/Oracle/InductionLimits.lean)
exhibits a pure additive F and a boxed numeral outside its accessible part
on which every qualifying pure h returns BOT. A pure h that detects a
node would detect some child of each detected node. Existence of a pure
program detecting the node and satisfying this persistence condition is
arithmetical. If it held at every inaccessible node of the universal
recursive graph, accessibility there would be arithmetical too.
Consequently, quantification over the completion matters even on pure inputs.

## Combining forward and backward rules

One test characterizes simultaneous induction in both directions.
For a backward transition F and a forward transition A, write D for
the least value closed under the first two rules below. The third rule
forces leastness, with the same meaning of additive as above.

```text
F y <= D                      additive h    h o A <= h    h <= h o F
--------      --------        --------------------------------------
 y <= D       A D <= D                         h D = BOT
```

Let V A x be the least z above x with A z <= z. Then
`D = V A (covariantSup F (V A))`. Indeed, the inner value u satisfies
`F y <= V A u` implies `y <= u`. This gives backward closure of V A u,
and V gives forward closure. Any joint bound z satisfies V A z = z,
so it bounds u and therefore V A u. The test works because h o A <= h
implies h o (V A) = h for join-preserving h. For completeness take
h = annihilator D. See [`mixedSup_horn_iff`](../Hstar/Oracle/CombinedInduction.lean).
Taking F to be the identity gives the least fixed point Y A. Taking A
to be the identity gives accessibility along F. This is a construction
in the completion with F fixed. It does not internalize the dependence
on F as a monotone combinator.

### Splitting a join

Two forward rules combine using existing pure combinators.
Write `|` for join and `P f g` for `V (f | g)`. Saturating f between
steps of g gives two equations for arbitrary completed f and g.

```text
Y (f | g) = Y ((V f) o g)
P f g     = (V f) o V (g o (V f))
```

For the first equation a fixed point x of the right-hand step satisfies
`x = V f (g x)`, so it bounds both f x and g x. Conversely every joint
bound is closed under that step. The second equation retains the initial
seed. See `Y_sup` and `intersection_split`.

There is a distinction between an empty seed and an arbitrary seed.
If `h o f <= h`, then `h (Y f) = h BOT` for every h by `observe_Y`.
For `h o (V f) = h`, `comp_closure_absorb` also uses preservation of
binary joins. To see the issue, let K and F select their first and
second argument respectively. Take f constant at F and set
`h x = x (x BOT TOP) BOT`. Then h K and h F are BOT, so h o f <= h.
Yet V f K is K | F and h (K | F) is TOP. The inner occurrence of x
can select its second argument while the outer one selects its first.

## Certificates as a dual order

Binary additive tests correspond exactly to completed bounds, in reverse
order. Write N x for the annihilator of x. A binary test returns only BOT
or TOP. Its bound is the greatest input on which it returns BOT.
[Certificates](../Hstar/Oracle/Certificates.lean) gives the following laws,
where meet means greatest lower bound and join means least upper bound.

```text
N x <= N y                 iff  y <= x
N (meet x y)                =   join (N x) (N y)
(N x) o f                   =   N (R_f x)       for additive f
```

Here R_f x is the greatest y satisfying f y <= x. Thus composing a test
with a transition takes the inverse image of its bound. Combining tests
by join intersects their bounds. Both operations are ordinary operations
in the calculus even when a bound has no program.

For backward transition f and forward transition a, N (mixedSup f a)
is the greatest additive h satisfying `h o a <= h <= h o f`.
For additive f alone the greatest persistent test is a fixed point.
In the notation of `Additive.greatest_fixed_test`,

```text
N (inductiveSup Set.univ f) = greatest additive h with h o f = h.
```

The qualifier additive includes strictness here. Without strictness
the constant TOP would always be a solution.

### Which certificates have comparison programs?

A quoted pure bound supplies an exact test on arbitrary completed inputs.
[CompletedAnnihilator](../Hstar/Pomagma/CompletedAnnihilator.lean)
proves `qann_eq`. For a canonical structural code b, the closed program
QANN b equals N (EVAL b). It enumerates free terms t and joins the
denotations of those for which t (EVAL b) <= BOT. Each such question
uses flat comparison. Every completed test vanishing at the bound is
the join of pure approximants that also vanish there. This proves
maximality. The recursive comparator itself fails the join law by
`oless_not_additive`.

The choice of TOP for failure is forced for any nontrivial strict test
with a single failure value on the whole completion. By `strict_boundary`,
every strict nonbottom observation sends TOP to TOP. A test returning
I for every failure would therefore have to restrict its domain.
On two canonical codes QNLESS does this. The equation `qann_qnless`
applies its verdict to TOP to recover the corresponding QANN result.

There are limits to representing the greatest certificate.
[AnnihilatorLimits](../Hstar/Pomagma/AnnihilatorLimits.lean)
proves `no_closed_accessibility_test`. For one pure additive transition,
no single closed comparison program detects precisely the inaccessible
states even on a primitive recursive family of boxed numerals. Otherwise
the complement of the complete coanalytic table would itself be
coanalytic, by observing the empty argument stack. In particular the
greatest certificate for this transition has no closed comparison program.
This leaves open whether different closed certificates can collectively
cover those failures.

## Reflecting a family of claims

[Reflection](../Hstar/Pomagma/Reflection.lean) gives a pure upper bound
for sound claims. A claim pairs a canonical code b with a proposed
lower bound x for its evaluation. Let G be the join of the pairs
(b, EVAL b) over canonical codes. Then

```text
PAIR b x <= G   iff   x <= EVAL b.
```

Apply both sides to the equality test for b. A Church pair passes both
fields to this test, so it returns x on the left and EVAL b on the
right. All other rows contribute BOT. The reverse implication follows
by monotonicity. The theorem `free_row_iff` uses free syntax and
`hybrid_row_iff` permits any function on the structural alphabet.

For any join D of canonical claims, `claims_iff` identifies D <= G
with D QANN = BOT. The forward direction uses `graph_qann` and holds
for arbitrary D. For a checker taking a proof code to a claim,
`hybrid_reflect_claim` recovers an individual inequality from one
successful check and a bound on all outputs. The bound is a hypothesis.
The theorem `local_sound` gives sufficient conditions to prove such a
bound by induction even when the generator retains auxiliary state.

## Transport and acceleration

Local inequalities can transfer a whole induction proof. Write W(F,G)
for covariantSup F G. To transport conclusions by an additive h and
premises by an arbitrary k, [`Additive.simulation`](../Hstar/Oracle/Induction.lean)
uses two comparisons.

```text
F' o h <= k o F     k o G <= G' o h
-----------------------------------
       h W(F,G) <= W(F',G')
```

Composing any two tests for the target with h and k gives tests for the
source. This proves transport without unfolding either induction.

For G = I abbreviate W(F,I) to W(F). Write V F for the least closure
under F. When F is additive, F o V F collects all positive finite
iterations. By `Additive.acceleration`, W(F o V F) = W(F). Dropping the
leading F would allow zero steps and force the accessible part to BOT.
By `Additive.simulation_closure`, for fixed additive F and fixed F' the
following rule has just one variable h.

```text
additive h    F' o h <= h o F o V F
-----------------------------------
           h W(F) <= W(F')
```

A single target step may therefore correspond to paths of varying positive
length in the source. The result concerns accessibility, with no assertion
that ordinal ranks or execution costs agree.

## Binding a semiset

[Bind](../Hstar/Oracle/Bind.lean) takes F y = BOOX y r. The following
laws apply to every pure transition r, with G = I.

* `bind_residual` gives R_F(X) = sup { box a | a pure, r a <= X }
  for every X other than TOP. The BOOX envelope excludes invalid inputs.
* `bind_reflect` gives y <= W iff BOOX y r <= W for arbitrary completed y.
  In particular box a <= W iff r a <= W on pure states.
* [Callback](../Hstar/Oracle/Callback.lean) proves
  `wellFoundedPart_boox` and `wellFoundedPart_additive`. A nonempty
  enumeration returns x on K x for every completed x.
  `enumeration_not_closure` separates it from the fixed points of V.

[WellFounded](../Hstar/Oracle/WellFounded.lean) uses Scott naturals.
Cast a state with natType, then apply natTest. A passing cast yields
a unique numeral. Its transition enumerates boxes of all children.
An error produces TOP. A partial state produces BOT, so it qualifies
immediately. For a pure edge program satisfying `Trees.ComputesChild e r`,
`Reach.wellFoundedPart_transition` identifies the whole value with

```text
sup { box x | x pure, natTest (natType x) = BOT }
  join sup { box (num n) | Acc r n }.
```

The first term is invisible to guarded equality lookup. `Reach.readout`
returns exactly I or BOT. [CutVerdict](../Hstar/Oracle/CutVerdict.lean)
proves the same for the earlier opposing cuts, even when the candidates
are restricted to any set containing all completed Church pairs.

[ReachStage](../Hstar/Oracle/ReachStage.lean) iterates the actual residual
starting at BOT. `Reach.stage_iff` says a numeral box lies below stage o
iff it is accessible with rank strictly less than o. The upper estimate
at a limit uses the lookup observation to exclude premature entry.
`Reach.full` reaches W by the supremum of the primitive recursively
presented well-orders for every primitive recursive relation. [Subgoal evaluation](subgoal-evaluation.md)
proves sharpness for one fixed graph and both universal evaluators.

[BindStrength](../Hstar/Oracle/BindStrength.lean), `bind_complete`, fixes
one graph. Exact I/BOT readouts by pure consumers give precisely the
coanalytic predicates. Total Boolean programs give precisely the
hyperarithmetical predicates. No pure SKJ behavior equals this W.
The reduction uses an existing complete predicate to choose the graph.
The transition contains no oracle calls.

## Recursive ALL_NUM

[AllNum](../Hstar/Oracle/AllNum.lean) uses the existing free SKJ syntax
with one abstracted oracle argument. A program t runs as t O. The input
is its syntactic data, with no operation quoting arbitrary denotations.
At a candidate oracle X, inspect all rows t X (num n).

| Condition | Answer |
| --- | --- |
| Some row fails to lie below I | TOP |
| All rows equal I | I |
| Otherwise | BOT |

This is monotone even on raw rows. The error condition persists upwards.
A success can increase to an error. Take the least fixed point of the
join of guarded entries. `AllNum.semi` covers all completed inputs.
`on_error` handles pure inputs rejected by CODE. `on_bot` returns BOT.
Requiring TOP at every input outside the total codes would force TOP
everywhere by monotonicity.

`AllNum.exact_iff` holds on every syntactic code including recursive calls.
For the whole-domain equation in `AllNum.reflect`, test = natTest composed
with natType and eval t = (t O) composed with natType. Then

```text
O {t} = I   iff   test = SUBS test (eval t).
```

The cast on the evaluator argument makes the equality meaningful even
off the numerals. No claim about the uncast equation is needed.
[Clash](../Hstar/Oracle/Clash.lean) proves failure of additivity by
joining two different silent programs.

[AllNumUpper](../Hstar/Oracle/AllNumUpper.lean) and
[AllNumLower](../Hstar/Oracle/AllNumLower.lean) give the coanalytic
observation bound, recursive accessibility programs, and exact Boolean
classification. [AllNumExact](../Hstar/Oracle/AllNumExact.lean),
`AllNum.exact_class`, distinguishes external equality from a positive
test. With errors allowed, exact I on primitive recursive program families
gives precisely differences of two coanalytic predicates. The empty stack
detects nonbottom and a BOT argument detects TOP. Conversely, given exact
I/BOT answers u and v, use the constant row u join (v TOP).

## Interdefinability and limits

[Sketch](../Hstar/Oracle/Sketch.lean) applies V to the update
z ↦ pair (z K) (O (z K)). On pair c BOT this gives pair c (O c).
`sketch_le_iff` reflects order. `sketch_intersection` reads out the
larger of two comparable answers at c under P.

[Representation](../Hstar/Oracle/Representation.lean) proves
`universal_allNum`, `universal_bind` and `Universal.to_sketch`. For each
of these universal constants O, a completed x equals b O for some finite
pure b iff the set of indices of pure behaviors below x is coanalytic.
For reconstruction, enumerate syntax indices, gate each decoded behavior
by an exact I/BOT membership answer, and join the results. Pure density
recovers x including its partial behavior. This proof uses internal syntax
data in the translation. It gives no small size bound on translators.

[FixedPointTest](../Hstar/Oracle/FixedPointTest.lean) settles the small Y
example. `yReject_eq_zeroFiber` realizes the residual at BOT by DIV of
a Church tree check on the function ignoring its base argument. Evaluating
the tree at I and BOT excludes every TOP leaf. `evaluation_dichotomy`
forces W for evaluation at any fixed argument to be BOT or TOP, since
K W <= W. `eval_Y_inductive` gives TOP.

[EffectiveBasis](../Hstar/Oracle/EffectiveBasis.lean) gives an obstruction
for additive F. `Additive.effective_iff` characterizes purity by an r.e.
family of sound pure conclusions whose join is rule-closed.
`Additive.not_re` forces a non-r.e. set of successful pure indices in
every nondefinable case. This indexes witnesses externally. Whether a
tiny parameter-free F can avoid any internally recoverable discrete
family remains open. No saturation or order-decision benchmark is implied.

## Review

```sh
lake test
lake env leanchecker Hstar.Pomagma.Reflection
export LEAN_NUM_THREADS=4
for m in Induction InductionLimits FixedPointTest CutVerdict BindStrength AllNumExact Representation EffectiveBasis Callback Clash ReachStage; do
  lake env leanchecker --fresh Hstar.Oracle.$m || exit 1
done
```

The headline statements and axiom checks are in
[Test/Headlines.lean](../Test/Headlines.lean).
