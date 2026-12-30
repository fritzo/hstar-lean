# Reflection as binary program facts

One unary relation and five binary relations suffice for the
[finite sequent calculus](finite-sequents.md). There are **eleven
auxiliary clauses and sixteen entailment clauses**, in addition to the
shared program equations. All relation arguments are ordinary programs.
All premises are positive. Rank labels are programs and the rules
need no external arithmetic or logical formula matching. Some clauses
have free program variables in the conclusion only. An implementation
can range them over the enumerated carrier or match the whole conclusion
against existing keys. Their cost needs measurement.

The Lean modules use the namespace
`Hstar.Observation.Completion.Reflection.Board`. At a fixed valid
alphabet, [`exact_iff`](../Hstar/Oracle/BoardRead.lean) identifies
derivability on packed inputs with the original finite sequent calculus
in both directions. Even on arbitrary endpoints, `Infer.read` proves
every derived fact decodes to a sequent. [`full`](../Hstar/Oracle/BoardCompile.lean)
translates every source derivation of full second-order arithmetic.

## Five auxiliary relations

Use ordinary application by juxtaposition. Write `I x = x`,
`K x y = x`, `B f g x = f (g x)`, and `[x,y]` for the pointwise pair
mapping an argument `u` to the pair of `x u` and `y u`. The projection
equations imply that this pairing is injective even in the generated
congruence. A level is a stack of constant functions ending at identity.
The labels remain distinct at a split presentation (`stage_injective`).
They count quantifier depth independently of the data presentation.

Here are the rules, with variables ranging over programs. An empty
left side means no premise. The displayed functions are term
abbreviations, defined below.

```
                                     => Level I
Level m                              => Level (K m)
                                     => Rise I base
Rise m f                             => Rise (K m) (B f)
Level m                              => Pad [m,m] I
Pad [m,n] f, Rise n g                => Pad [m,K n] (B g f)
                                     => Same I zero
                                     => Same (K I) one
Same m f                             => Same (K (K m)) (lift (lift f))
Pad [m,n] g, Same n f                => Blend [m,n] [n,arrange g I f]
Pad [n,m] g, Same m f                => Blend [m,n] [m,arrange I g f]
```

* [`Rise` and `Pad`](../Hstar/Oracle/BoardPads.lean) raise a result
  one level or several levels. The constant `base` is
  [`Merge.promoteBase`](../Hstar/Oracle/MergePromotion.lean).
* `Same` builds the conjunction for two results of the same rank.
  The constants [`zero` and `one`](../Hstar/Oracle/MergePair.lean)
  are respectively the product of two equations and the
  [mask construction](sequent-algebra.md#conjunction-without-a-datatype).
  The term `lift f` supplies two independent challenges to its
  arguments and combines the two responses with `f`.
* [`Blend`](../Hstar/Oracle/BoardBlend.lean) aligns the lower of two
  levels with the higher. The term `arrange g h f` maps inputs `x,y`
  to `f (g x) (h y)`. Both branches agree at equal ranks. The theorem
  `blend_iff` identifies the result exactly, including the program.

## Entailment

The [sixteen rules](../Hstar/Oracle/BoardRules.lean) use a binary
relation `Infer`. Every cell of rank label `m` and body `x` has key
`[m,x]`. The helper [`Entry`](../Hstar/Oracle/BoardEntry.lean) is a
pair of rule variables. Its `Good` premise is a unary `Level` check
on its first field. The remaining abbreviations expand in place.

For example, write `f@(x,y)` for the pointwise program
`u ↦ f (x u) (y u)`. One projection clause expands to

```
Level m, Level n, Blend [m,n] [r,f] => Infer [r,f@(x,y)] [m,x]
```

The same `Blend` premise implements a meet anywhere in a rule.
Negation of `[m,x]` has key `[K m,B K x]`. A universal quantifier
adds a second level and abstracts a paired argument. The abbreviations
for implication, guarded quantification and agreement expand to finite
conjunctions of premises with shared variables. A witness used only in
an antecedent becomes an ordinary rule variable. The comprehension
clause discards the witness slot. It never generates an object in the
conclusion. The direct totality clause has two fixed programs once the
alphabet is selected.

## The full entailment list

Fifteen rules are shared. One initial fact selects the original calculus.
Write `p |- q` for `Infer` on the keys of entries `p,q`. Variables
`p,q,t` each require a `Level` premise on their label, and `m` requires
`Level m`. The transitivity rule alone takes arbitrary keys directly.
Use `p[x]` for right composition of the body with a program `x`,
`p & q` for conjunction via a `Blend` premise, and `~p` for negation.
Every occurrence of a compound operation expands as in
[BoardEntry](../Hstar/Oracle/BoardEntry.lean).

Write `hd,tl` for the two projections, `BOT,TOP` for least and greatest
behavior, and `eq(x,y)` for the entry with key `[I,[x,y]]`. Let
`unit = eq(K BOT,K BOT)` and `fail = eq(K BOT,K TOP)`. The entry
`ask(m,x)` has label `m` and body sending an environment `w` to
`x (tl w) (hd w)`. An explicit key in the list stands for its entry.

```
                                    => p |- p
p |- q, q |- t                      => p |- t
p |- q                              => p[x] |- q[x]
                                    => p & q |- p
                                    => p & q |- q
p |- q, p |- t                      => p |- q & t
p[tl] & ask(m,x) |- fail            => p |- [K m,x]
p |- [K m,x]                        => p[tl] & ask(m,x) |- fail
                                    => ~~[I,x] |- [I,x]
                                    => p |- eq(x,x)
                                    => eq(a,b) & p[[b,tl]] |- p[[a,tl]]
```

In the last line only, `a = B hd hd` and `b = B tl hd` are fixed.
The paired environment contains the two values being compared and
the old environment. The programs `[b,tl]` and `[a,tl]` retain that
same old environment through replacement.

The last four shared clauses handle constructor coverage and
comprehension. Let `d` recognize the orbit of seed `z` under constructor
`s`, `start = [K z,I]`, `advance = [B s hd,tl]` and `pack = [hd,tl]`.
Write `all(d,q)` for the universal quantifier on data and `agree(d,q)`
for the [agreement test](horn-reflection.md#five-more-clauses).
At a pair of witness and environment this test requires the zeros
of that single witness to agree with the query on every datum.

```
                                             => unit |- d[K z]
                                             => d |- d[s]
p |- q[start], d[hd] & p[tl] |- q[advance]  => p |- all(d,q)
agree(d,q)[pack] |- p[tl]                    => unit |- p
```

The original initial fact is the quantified predecessor totality
sequent `LongStep(prev) |- LongGoal`, defined along with the
[rank-zero alternative](compact-totality.md). The 27 clauses in this
version exclude the eighteen program equation schemes and congruence.

## What this establishes

The rule list is finite at a fixed alphabet. The encoding has the
relation arities of a binary equational database. The lower bound
assumes unbounded availability of terms. For example the projection
rule can fire on a finite database only when the relevant keys and
subexpressions have been enumerated. Clause count gives little
information about that probability. Even a sequent that fits may require unavailable
rank alignment terms or a large agreement premise. There is no engine integration in this result.

```sh
lake build Hstar.Oracle.BoardRead
lake env leanchecker Hstar.Oracle.BoardRead
lake test
```

[Space measurements](sequent-costs.md) compare four guard programs
and count the supporting terms for projections and comprehension.
