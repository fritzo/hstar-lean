# Two programs for binary languages

The programs `S B` and `B (S I)` freely generate a monoid under
composition in the completed program model. Distinct words are
incomparable. Taking joins of words embeds the entire powerset of
binary words into the information order. Under a specific family of
finite observations, join, composition and Scott closure implement
union, concatenation and Kleene star. The choice of observations matters.

## Letters and words

Write application by juxtaposition, `I` for identity, `K x y = x`,
`B f g x = f (g x)`, `C f x y = f y x`, and `S f g x = f x (g x)`.
Let `∘` denote composition. Set

```text
letter 0 = S B           so    letter 0 x a b = a (x a b)
letter 1 = B (S I)       so    letter 1 x a b = b (x a b)
code of the empty word = I
code (c :: u) = letter c ∘ code u
```

Here `c :: u` prepends letter `c` to word `u`. In Lean the two letters
are `false` and `true`. These are the two unary operations of a signature
with one additional hole. Running on the ordinary Lean list constructors
recovers the word. The [compiler for natural folds](lean-folds.md)
therefore proves both concatenation and negative order facts in a
background Horn theory. In [ChurchBinary](../Hstar/Oracle/ChurchBinary.lean)
see `append`, `different` and `order`. The negative theorem holds even
for a proper prefix.

## A finite observation for each word

One fixed triple of arguments turns a program into a tree of choices.
Write `BOT` and `TOP` for bottom and top, and `[x,y] f = f x y` for
pairing. Set

```text
seed     = K (K K)
zero x   = K [x,BOT]
one x    = K [BOT,x]
view p   = p seed zero one
```

On the empty word the view is `K`. On a nonempty word the first bit
chooses which branch contains the remaining view. To test the empty
word apply to `TOP,BOT`. To consume a zero apply to `BOT,K`, then
continue. To consume a one apply to `BOT,K I`, then continue. Thus
testing a word of length `m` takes a list of exactly `2m + 5` arguments
including the initial three. This is an argument count, independent
of the number of reductions or intermediate program classes.

[BinaryProbe](../Hstar/Oracle/BinaryProbe.lean) proves the resulting
equations for every pair of words with the background equations.
[BinaryLanguage](../Hstar/Oracle/BinaryLanguage.lean) compiles the
argument list to one finite term `query v`. Application distributes
over arbitrary joins in the function position. Thus for a set of
words `L` and its canonical program `language L` we have

```text
language L = join of code u for all u in L
query v (language L) = TOP if v belongs to L, BOT otherwise
language L ≤ language M    iff    L is a subset of M
```

The join exists in the completion. A finite term for each query gives
no such guarantee for an arbitrary language.

## Where the equation fails

There are programs distinguishable outside this interface. Write
`⊔` for binary join, `a = S B`.
[BinaryBranch.gap](../Hstar/Oracle/BinaryBranch.lean) proves

```text
a ∘ (I ⊔ code [1])   is not below   code [0] ⊔ code [0,1].
```

The distinguishing argument tests its input in two ways. It sends
both selectors `K` and `K I` to bottom but their join to top.
Consequently replacing an internal choice by a join of complete
words can lose information.

## What composes

Use the same observations with arbitrary continuations. Write
`Accept p v` when `query v p` is nonbottom. A program `p` realizes
a language `L` when for **every** continuation program `t`,

```text
Accept (p ∘ t) v   iff   v = u ++ w for some u in L with Accept t w
```

Here `++` is word concatenation. This condition recovers the language
by taking `t = I`. It holds for each canonical program. It is stable
under composition, and arbitrary joins realize unions.
[BinaryStar](../Hstar/Oracle/BinaryStar.lean) proves that if `p`
realizes `L`, the Scott closure `V p` realizes the language of all finite
concatenations of words in `L`, including the empty concatenation.
The proof uses the increasing stages `r 0 = I` and
`r (n+1) = I ⊔ (p ∘ r n)`. Their supremum is `V p` by continuity
on directed joins and leastness. Replacing these stages by joins of
powers would require additional justification.

The namespace is
`Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary`.
See `Realizes.read`, `Realizes.times_closed`, `Realizes.sup` and
`Realizes.closure`. The results for languages are semantic theorems
in Lean. The Horn replay here is for individual words and their tests.

```sh
lake build Hstar.Oracle.BinaryBranch Hstar.Oracle.BinaryStar
lake env leanchecker Hstar.Oracle.BinaryProbe Hstar.Oracle.BinaryStar
```
