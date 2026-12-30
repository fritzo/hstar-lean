# Twenty Horn clauses on two binary relations

Four rank clauses and sixteen proof clauses suffice for the
[full translation](binary-reflection.md). At every valid alphabet
[Table.proof_iff](../Hstar/Oracle/BoardTwenty.lean) equates this
presentation with the 27 clauses on **all pairs of program keys**.
`Table.full` translates open derivations of full second-order arithmetic.
All theorem names here are relative to
`Hstar.Observation.Completion.Reflection.Board`. The same background
[program equations](conversion-audit.md) remain in force.

## Computing alignment in one relation

The [four clauses](../Hstar/Oracle/BoardAlign.lean) traverse the
diagonal and then either side of the table of rank pairs. Write
`[x,y]` for a pointwise pair and use right nesting for longer lists.
Let `A(x,y,p,q,r,b,s,t)` abbreviate a single binary fact
`Align [x,y] [p,q,r,b,s,t]`. The label `r` is the higher of `x,y`.
Programs `p,q` raise the respective inputs to that rank. The program
`b` promotes one step from there. Programs `s,t` combine answers by
conjunction at that rank and the next. With the
[original operations](binary-reflection.md#five-auxiliary-relations)
let `L s = lift (lift s)`. Juxtaposition denotes application.

```
                 => A(I,I,I,I,I,base,zero,one)
A(r,r,I,I,r,b,s,t) => A(K r,K r,I,I,K r,B b,t,L s)
A(r,x,I,q,r,b,s,t) => A(K r,x,I,B b q,K r,B b,t,L s)
A(x,r,p,I,r,b,s,t) => A(x,K r,B b p,I,K r,B b,t,L s)
```

Here `I` is identity, `K` forms constants and `B` composes programs.
A single step can update the conjunction by retaining two adjacent
values because its recursion advances two levels. The theorem
`align` constructs each pair. Conversely, `Align.read` decodes every
fact by injectivity of pointwise pairing and of the rank labels.

## Reading the sixteen rules

Use the [entailment list](binary-reflection.md#the-full-entailment-list)
with the [fixed existence conclusion](existence-facts.md). Make these
[two substitutions](../Hstar/Oracle/BoardTable.lean) throughout.

* For a level check on `x`, require `Align [x,x] z` with a fresh
  program variable `z` in the premise.
* For a conjunction with input ranks `x,y`, use the fact
  `A(x,y,p,q,r,b,s,t)`. The output rank is `r` and the operator is
  `arrange p q s`. Inline that operator in the result body.

All additional variables occur in ordinary positive premises.
The second relation is the binary entailment `Table.Proof`.
The exact clauses, including substitution and comprehension, are
[listed in Lean](../Hstar/Oracle/BoardTwenty.lean). `Table.encode`
and `Table.decode` implement both directions of proof translation.

## Space and proof yield

The smaller rule list has a substantial startup cost. These counts
are distinct syntax subterms needed to populate all rank pairs below
a cutoff. The last two columns count the additional subterms if every
resulting conjunction program is already present.

| Levels | Eleven rules | Four rules | Extra for eleven | Extra for four |
|---:|---:|---:|---:|---:|
| 1 | 76 | 186 | 4 | 122 |
| 4 | 325 | 312 | 42 | 103 |
| 10 | 1,003 | 780 | 228 | 454 |
| 32 | 7,801 | 4,960 | 2,142 | 3,897 |

At 4,096 classes the original [mixed pool](reflection-search.md)
contained no complete alignment row. It supported 40,737 entailments
using 27-fact and only 45 using 20. Prepending the new table through
rank nine to the mixed order and refilling to the same budget gave
**identical sets of 37,817 entailments**. With the same prefix on the
witness order, both gave the same 45,003 facts. This comparison
measures the two presentations on identical programs within each
run. Reserving space for both rank representations displaces other
programs. The logical equivalence does not settle which ordering or
which representation to use in search.

To reproduce these measurements after the
[export step](reflection-search.md#reproduction), run
`python3 scripts/reflection/align.py "$REFLECTION_BASIS"`.
