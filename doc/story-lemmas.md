# Story lemmas

Results supporting the arc in `papers/acombinator/story.md`.

## ST1: the OR table (proved)

`BoolTables.or_classification` proves that exactly ten tables on
BOT, K, F, TOP extend the classical truth table of OR within
`BOOL -> BOOL -> BOOL`. Each table has an explicit closed SKJ witness, and
`inhabitant_ext` shows that an inhabitant is determined by its table.

`BoolTables.or_greatest` proves that the BOOL cast of Plotkin's parallel-or,
`\x y. x K y | y K x`, is greatest among all programs, typed or untyped, that
agree with OR on K and F. Its table is `BKBX KKKX BKFX XXXX`. It returns TOP
if either argument is TOP, otherwise K if either is K, otherwise BOT if either
is BOT, and otherwise F. There is no least OR.

`BoolTables.no_pure_or_above_both` proves that no pure program computing OR
lies above both the left-first OR `\x y. x K y` and the right-first OR
`\x y. y K x`, so pure OR has no greatest implementation. The proof uses
`pure_sequential`: a pure binary function that diverges at `(BOT, BOT)` is
strict in one fixed coordinate.

Rows are `x = BOT, K, F, TOP` and columns are `y = BOT, K, F, TOP`, with
`X` for TOP.

```text
BBBB BKKX BKFX XXXX    BBBX KKKX BKFX XXXX
BBBB KKKK BKFX XXXX    BKBX BKKX BKFX BKXX
BBBB KKKX BKFX XXXX    BKBX BKKX BKFX BXXX
BBBX BKKX BKFX BXXX    BKBX BKKX BKFX XXXX
BBBX BKKX BKFX XXXX    BKBX KKKX BKFX XXXX
```

Of the 81 monotone tables extending OR, the other 71 are excluded by
`table_sequential`. If a table entry at `(x, y)` is not below the entry at
`(x', y')`, then a coordinate where the pairs differ is demanded first, and
setting that coordinate of `(x', y')` to TOP gives TOP. The general form is
`top_sequential`.

For example, the strict OR with BOT at both `(TOP, BOT)` and `(BOT, TOP)`
is excluded, because a program must inspect one argument first.

On BOT, K, F the ten tables restrict to the four monotone extensions of OR:
strict, left-first, right-first and parallel.

A finite model of joins of decision trees gives 4019 tables on all of
`BOOL -> BOOL -> BOOL`, equal to the monotone sequential tables. That count
was computed by script and is not a Lean theorem.

## ST2: the SEMI wall (proved)

`SemiWall` proves, for closed terms:

```text
t <= I          iff  SEMI t BOT diverges
t converges     iff  not (DIV t <= I)
(t, I) admissible  iff  SEMI t BOT diverges
```

So comparison with I and divergence are many-one equivalent, and `f <= I`
is co-semidecidable. `PartrecCompiler.convergence_undecidable` proves
convergence undecidable by compiling a universal function into SKJ.
`le_identity_not_re` and `admissible_not_re` conclude that neither `t <= I`
nor the admissible pairs are recursively enumerable.

## ST3: `DIV = V K` (already proved)

`Term.div` is defined as `V K`. `Behavior.div_range`, `div_bot` and
`div_eq_top_of_ne_bot` give its two values. Also `aConstructor_k` proves
`A K = DIV`.

## ST4: A without V (definitions checked)

A dependency audit of the Lean definitions finds that these do not use V:
A, raw SEMI, raw BOOOL, every raw polynomial type, the hereditary casts, and
the Church numeral type. The disambiguated BOOL and the exact types do use
V, through the intersection P. The AND table therefore belongs after V in
the paper, while Church numerals can come before it.
