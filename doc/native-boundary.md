# Which bridges can replace separation?

Native comparisons alone leave a specific comprehension theorem unprovable
after deletion of the separation clause. This holds even with negative
evidence and contraposition. The claim concerns the given translation.

## A second interpretation

Run the logic on two inputs at once. Program denotations, order,
strictness and closure stay exactly the same. An equality test succeeds
when it succeeds in both coordinates. Quantifiers range over pairs and
logical negation negates the joint answer. See `WorkSquare`.

Call a formula componentwise when truth on a pair is equivalent to truth
in both coordinates individually. Equality, substitution, conjunction
and universal quantification preserve this property. So does negating a
constant answer. For such formulas both signs of a sequent agree between
interpretations, by testing diagonal pairs in one direction. See
`WorkComponent`.

## A restriction on replacements

`Work.Square.boundary` checks both choices of projection rules. Include
the eighteen clauses of `Square.bridges` in both systems. They exchange
equality, order, failures of order, zero-set inclusion and guarded
comparisons with native facts. Add any further certified rules whose
claims agree in the two interpretations. With separation the system
proves the translation of the existence of the set of nonzero numbers.
Without it the same translation fails in the second interpretation.
This also covers arbitrary sound rules confined to native program facts.
It does not rule out different translations or other logical principles.

## A small test for candidate axioms

Let `BOT` and `TOP` be the least and greatest programs. The program
`DIV` sends the least program to itself and every other program to
the greatest. For each program `f`, consider the pointwise implication

    f e differs from BOT  implies  DIV (f e) = TOP

where `e` is the input and difference is logical negation of equality.
`Work.dichotomy_ok` proves both directions in the intended model.
Even for the identity program the forward direction fails at the pair
of least and greatest inputs. Hence it escapes the restriction above
(`Work.Square.split_boundary`). Passing this test alone does not establish
a lower bound.

Run `lake build Hstar.Oracle.WorkDichotomy` to check these results.
