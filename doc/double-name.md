# Computing without a decoder

Double annihilation is a finite order embedding of **all** completed
programs into two-valued tests. It supports application and reflects
equality and inequality. No completed program can undo it.

## Three short terms

Write `N x` for the largest test vanishing on `x`, as in
[sparse duality](sparse-duality.md). Write `B` for composition, `C` for
argument exchange, `I` for identity and `DIV` for the test returning
`BOT` on `BOT` and `TOP` otherwise. Application associates to the left.
The following equations define the encoding, the action of an ordinary
program on an encoded argument, and application inside the image.

```
Q = B DIV ∘ C I
Q x k = DIV (k x)
Q x = N (N x)
Q (f x) = Q x ∘ C B f
call u v = u ∘ B v ∘ B
call (Q f) (Q x) = Q (f x)
```

[DoubleName](../Hstar/Oracle/DoubleName.lean) proves that `Q`
preserves and reflects information order because `N` reverses and
reflects it. [DoubleAction](../Hstar/Oracle/DoubleAction.lean) gives the
program equations and their finite terms. The computation takes place
inside the image. An external observer can recover any zero test
`k x = BOT` using `Q x k = BOT`.

Choice requires care. [DoubleJoin](../Hstar/Oracle/DoubleJoin.lean)
proves `Q K ⊔ Q (K I) < Q (K ⊔ K I)`, where `K` and `K I` select the
first and second argument. The callback `t ↦ t (t BOT I) BOT` fails
on either selector alone but succeeds on their join. Use the encoded
join combinator applied twice for source-level choice.

## Why decoding fails

[HeightLimit](../Hstar/Oracle/HeightLimit.lean) proves a more general
obstruction. Suppose `f BOT = BOT`, `DIV ∘ p = p` and `f p ≤ I`.
Then `f p = BOT`. In particular no program can send even one input to
`BOT` and a two-valued test to `I`. A decoder would need to do this for
`Q BOT` and `Q I`.

The proof distinguishes bounded output height from finite syntax.
A program has height at most `n` here if it returns only `BOT` or `TOP`
after any `n` arguments. Identity itself has finite syntax and unbounded
height.

1. [FiniteHeight](../Hstar/Oracle/FiniteHeight.lean) shows that a
   bounded-height value below identity is bottom. Feed it a function
   ignoring many arguments before returning any value below and distinct
   from `TOP`. The height bound forces the result to be bottom. Such
   delayed inputs approach `TOP` by noncompactness and continuity.
2. [HeightStrict](../Hstar/Oracle/HeightStrict.lean) proves that a
   strict finite normal Böhm tree preserves bounded height. Every
   surviving head must be the strict input. Extra abstractions add only
   bounded delay and finite joins take a common upper bound on delays.
3. Approximate a strict program from below by strict finite trees.
   Approximate the input in the form `DIV ∘ p`, keeping the output
   two-valued at every stage. Every piece now vanishes by the first two
   results. Directed continuity finishes the proof.

Thus this is an applicative representation with a separate observation
interface. It supplies neither a program retraction nor a decision
procedure for checking image membership.

Run `lake build Hstar.Oracle.DoubleJoin`.
