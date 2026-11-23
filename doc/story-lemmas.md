# Story lemmas

Results supporting the arc in `papers/acombinator/story.md`.

## ST1: the AND table (proved)

`BoolTables.and_classification` proves that exactly ten tables on
BOT, K, F, TOP extend the classical truth table of AND within
`BOOL -> BOOL -> BOOL`. Each table has an explicit closed SKJ witness, and
`inhabitant_ext` shows that an inhabitant is determined by its table.

`BoolTables.and_greatest` proves that the table `BBFX BKFX FFFX XXXX` is
greatest among all programs, typed or untyped, that agree with AND on K and
F. It returns TOP if either argument is TOP, otherwise F if either is F,
otherwise BOT if either is BOT, and otherwise K. There is no least AND.

Rows are `x = BOT, K, F, TOP` and columns are `y = BOT, K, F, TOP`, with
`X` for TOP.

```text
BBBB BKFX BFFX XXXX    BBBX BKFX FFFX XXXX
BBBB BKFX FFFF XXXX    BBFX BKFX BFFX BXFX
BBBB BKFX FFFX XXXX    BBFX BKFX BFFX BXXX
BBBX BKFX BFFX BXXX    BBFX BKFX BFFX XXXX
BBBX BKFX BFFX XXXX    BBFX BKFX FFFX XXXX
```

Of the 81 monotone tables extending AND, the other 71 are excluded by
`table_sequential`. If a table entry at `(x, y)` is not below the entry at
`(x', y')`, then a coordinate where the pairs differ is demanded first, and
setting that coordinate of `(x', y')` to TOP gives TOP. The general form is
`top_sequential`.

For example, the strict AND with BOT at both `(TOP, BOT)` and `(BOT, TOP)`
is excluded, because a program must inspect one argument first.

A finite model of joins of decision trees gives 4019 tables on all of
`BOOL -> BOOL -> BOOL`, equal to the monotone sequential tables. That count
was computed by script and is not a Lean theorem.

## ST2: the SEMI wall (reduction proved)

`SemiWall` proves, for closed terms:

```text
t <= I          iff  SEMI t BOT diverges
t converges     iff  not (DIV t <= I)
(t, I) admissible  iff  SEMI t BOT diverges
```

So comparison with I and divergence are many-one equivalent, and `f <= I`
is co-semidecidable. Undecidability then follows from the classical
undecidability of solvability (Scott-Curry), which is not formalized here
and remains in [todo.md](todo.md). Given it, the admissible pairs are not
recursively enumerable.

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
