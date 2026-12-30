# Sequent logic without ranks

Twelve positive implications suffice for the shared logical part of the
arithmetic compiler. They use equality, pairing and rejection directly.
They eliminate computations of maxima and checks of numeral inputs.
The [ranked alternative](direct-clauses.md) uses one natural number for
the whole query.

## Reading a program

Three disjoint output shapes carry the proposition and its operands.
Write `K a` for the constant function with value `a`, `[a,b]` for a
pair, and juxtaposition for application.

| Value | Meaning |
| --- | --- |
| `K [a,b]` | The two values are equal |
| `[a,b]` | Both values express true propositions |
| `K (K f)` | For every input `x`, the proposition expressed by `f x` is false |

A sequent `p ⊢ q` requires both programs to express propositions at
every environment, with truth of the first implying truth of the second.
It can be stored as a unary fact on their pair. In particular `p ⊢ p`
certifies formation. There is no unrestricted reflexivity clause.

## Logical rules

The [rules](../Hstar/Oracle/FlatRules.lean) operate directly on programs.
Write `p[t]` for composition with `t`, `eq(x,y)` for equality of outputs
and `p & q` for pointwise pairing. Let `h,t` project the head and tail,
`pack = h & t`, and `F` be equality of constant least and greatest values.
Rejection `R q` at environment `e` produces `K (K (λx. q [x,e]))`.
Negation is `N q = R (q[t])`. Use `L = h[h]`, `D = t[h]` and
`keep x = x & t`. In the table `ok p` abbreviates `p ⊢ p`.
The reversible row counts twice.

```text
                             ⇒ ok eq(x,y)
p ⊢ q, q ⊢ u                 ⇒ p ⊢ u
p ⊢ q                        ⇒ p[x] ⊢ q[x]
ok p, ok q                   ⇒ p & q ⊢ p
ok p, ok q                   ⇒ p & q ⊢ q
p ⊢ q, p ⊢ u                 ⇒ p ⊢ q & u
p ⊢ R q                      ⇔ p[t] & q[pack] ⊢ F
ok q                         ⇒ ok (R q)
ok q                         ⇒ N (N q) ⊢ q
ok p                         ⇒ p ⊢ eq(x,x)
ok p                         ⇒ eq(L,D) & p[keep D] ⊢ p[keep L]
```

## Proof boundary

[Flat.Rules.logic](../Hstar/Oracle/FlatRules.lean) derives the shared
sequent interface. A [shape](../Hstar/Oracle/FlatShape.lean) in Lean
guides compilation. The equations `erase_pull`, `erase_meet` and
`erase_all` check substitution, conjunction and universal quantification.
Pairing two formulas needs no adjustment to a common rank.

[Decodes.unique](../Hstar/Oracle/FlatMeaning.lean) proves that each
value has at most one meaning. The [model](../Hstar/Oracle/FlatModel.lean)
validates all twelve rules for arbitrary completed programs, even
programs outside the compiler image. The reconstruction `pack` in
the reversible row is essential there. [Flat.without_pack](../Hstar/Oracle/FlatRepack.lean)
exhibits a body that decodes on every pair and fails at the least
value. Replacing `q[pack]` by `q` would require that body to decode
on all inputs.

Repeated tests retain local structure, and a quantified body is a
function. Whether this pays for removing the rank operations is a
saturation question. These twelve rules alone make no existence or
induction claim.

```sh
lake build Hstar.Oracle.FlatRules Hstar.Oracle.FlatRepack
lake env leanchecker Hstar.Oracle.FlatShape Hstar.Oracle.FlatRules Hstar.Oracle.FlatRepack
```

## The mathematical principles

Two more implications suffice for the full source compiler.
[Flat.Theory.compile](../Hstar/Oracle/FlatCompile.lean) works on a
program algebra with the specified conversion laws.
[Flat.sound](../Hstar/Oracle/FlatSound.lean) verifies both implications
on the quotient for a valid data orbit and a membership action
representing all subsets. The action sends a datum and set name to a
new name. Membership says the resulting name equals the given name.

* Comprehension takes `ok q` to `R (matches q) ⊢ F`.
  At an environment `[y,e]`, `matches q` asserts that for every datum
  `x`, membership in `y` agrees with `q [x,e]`. The
  [exact reading](../Hstar/Oracle/FlatWitness.lean) is that each
  environment has some such name. No program must compute it.
* [Fixed point induction](fixed-point-induction.md) takes a proof of
  preservation of a family of equations to their validity at the
  least fixed point. Its premise alone certifies formation of the guard.
  The [same proof](../Hstar/Oracle/LoopCallback.lean) of equational
  induction works in both representations.

[Flat.source_iff](../Hstar/Oracle/FlatTruth.lean) proves that the
translated sequent is valid exactly when the source formula is true
under all assignments. In the reverse direction any environment
satisfying the sort guards supplies an assignment by projection.
This equivalence concerns truth in the full model. The proof
translation concerns derivations in the formal source calculus.
