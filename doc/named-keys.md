# Short application forms for long clauses

Use one application for the entire comprehension proof and two for
each end of induction. [WorkNames](../Hstar/Oracle/WorkNames.lean)
checks these optional rules. Each name is a constant built from the
substitution, constant and join combinators `S,K,J` by application.
No new function of positive arity is involved.

## Suggested comparisons

Read `Proof` as the unary relation on pairs of formulas, `Form` as
well-formedness, `p,q` as programs used as formulas and `b` as a recursion
body. Each row is a forward implication with at most two variables.

```text
Form q                    => Proof(Request q)
Form q                    => Proof(Substitution q)
Proof(Invariant p b)      => Proof(Conclusion p b)
Proof(InvariantRev b p)   => Proof(ConclusionRev b p)
```

The last two rows have the same mathematical meaning. Try one at a
time. The first shares partial applications across recursion bodies,
the second across predicates. The first two rows are `Alias.requests`.
The induction rows are `Alias.inductionKeys false` and
`Alias.inductionKeys true`. Use `Alias.expansion` with the corresponding
Boolean to identify these applications with the full spellings.
Expansion consists of four unconditional equations. Their forward
admissibility is proved in `Alias.expansion_admissible`.

The definitions abstract the complete unary keys from
[annihilator comprehension](../Hstar/Oracle/AnnihilatorClauses.lean),
[combined substitution](../Hstar/Oracle/ClassicalTransport.lean) and
[fixed point induction](../Hstar/Oracle/TripleClauses.lean).
For example `Request q` includes the pairing with falsehood, and
`Invariant p b` already pairs the invariant with its substitution by
`b`. This distinction matters when writing a trigger.

## Costs and evidence

The table counts distinct syntactic applications with a variable in
their subtree, before and after naming. The last column counts distinct
closed applications in the fully expanded definition with exact sharing.

| Key | Original | Named | Closed cost |
| --- | ---: | ---: | ---: |
| Request | 54 | 1 | 161 |
| Substitution | 17 | 1 | 89 |
| Invariant, either order | 13 | 2 | 92 |
| Conclusion, either order | 11 | 2 | 82 |

All six definitions together use 264 distinct closed applications.
These are structural counts. Native composition edges, shared constants,
existing equivalences and the distribution of enumerated terms can change
the economics substantially. Naming an input may make it rarer. A named
output can be stranded if no consumer reaches it. Record matches of both
ends, successful new facts and subsequent exports to program facts.

```sh
lake build Hstar.Oracle.WorkNames
lake env lean --run scripts/key_forms.lean
lake env lean --run scripts/key_forms.lean definitions
```

The last command emits a list of shared subexpressions. The numbered
labels are local references to earlier expressions, with no additional
primitive meanings.

## Replacement guarantee

The [generic version](../Hstar/Oracle/WorkRename.lean) allows a separate
policy for each rule and proof pattern. A policy chooses the original
spelling, an application form, or an application form with argument order
reversed. Background laws and reflection stay in place. Theorems
`Alias.certified` and `Alias.arithmetic` establish model validity and
translation of every source proof, even with arbitrary further certified
extensions. The proof uses finite equational conversion to recover the
original forward steps. No bound on the size of a finite database follows.

The concrete rows above are shortcuts to add to the reference theory.
When replacing the original clauses outright using `Alias.theory`,
the formation premise is still the self-sequent of the formula. Replacing
that premise with `Form` also requires the corresponding formation bridge.
