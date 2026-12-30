# Strict complements in one equation

A single equation checks a complement on any selectable, enumerated
datatype. The check gives a [32nd Horn clause](../Hstar/Oracle/BoardComplement.lean)
alongside [compact totality](compact-totality.md). It has one entailment
premise and a level check. No operation computes the missing witness.

Lean names below are relative to
`Hstar.Observation.Completion.Reflection`.

## What the witness must do

A strict complement has one extra obligation beyond complementary zeros.
Let `D` be a domain, `x` a datum, `w` the witness and `f` the parameter.
Write `BOT` and `TOP` for least and greatest behavior. A program is
strict if it sends `BOT` to `BOT`. We require

```
w x = BOT    iff    f x differs from BOT
w x BOT = BOT
```

The second line matters. The constant greatest program has the right
zeros for the complement of the constant least program but fails
strictness (`Complement.strict_needed`). The stronger witnesses exist
in the completion whenever every datum has a selector returning the
identity there and the least behavior elsewhere. Join the selectors of
the zeros of `f`. This also handles the empty domain.

## The equation

A guarded comparison has room to check a global zero test. Write `+`
for join, `B u v x = u (v x)` for composition, `S u v x = u x (v x)`
for substitution, and `DIV` for the program fixing `BOT` and sending
every other input to `TOP`. Let `E` enumerate the domain by joining
callback results. Use the guard `G p c = E (S c p)` for callbacks `c`.

Define `bad = E (S w (B DIV f))`. The complete test is

```
DIV bad + G (B DIV (w + f)) = G TOP
```

Apply both sides to `BOT`. Every guarded result is strict, so
`bad` must be `BOT`. This leaves just the guarded equation. Conversely
the two separate conditions imply the displayed equation
([`Complement.fuse`](../Hstar/Oracle/ComplementMask.lean)).

At each datum, the zero test says `w x (DIV (f x)) = BOT`. This
implies strictness by monotonicity. The switch lemma forces one of
`w x` and `f x` to be least. The guarded equation says their join
is nonzero, so exactly one is least. These conditions are also
sufficient (`Complement.mask_iff`, `Complement.check_iff`).

## The rule and the scope of the result

Treat the input as a pair of witness and old environment. Write
`hd,tl` for the projections, `p[t]` for substitution by a program
`t`, `unit` for the true equation and `p |- q` for the binary entailment
fact. The key `request(f)` tests the displayed equation with witness
`hd` and parameter `f` applied to the tail. For any entry `q` with a
valid rank label we have one clause.

```
request(f) |- q[tl]    =>    unit |- q
```

The witness is shared over the entire domain. The rule can operate
at rank zero on both sides. [`Complement.request_at`](../Hstar/Oracle/ComplementTerms.lean)
checks the finite program. `Board.plus_sound` and `Board.plus_full`
show soundness and preservation of the full proof translation under
arbitrary interleaving with the previous rules.

In a collection of programs closed under the required operations and
containing a split seed, constructor and decoder, assume the equation
has a witness in the collection for every parameter there.
[`Complement.HasChecks.arithmetic`](../Hstar/Oracle/ComplementTables.lean)
then gives witnesses in the collection for all arithmetic formulas
with matching parameters. On any nonempty selectable enumerated domain,
`Complement.no_choice` rules out even a completed program uniformly
selecting witnesses.

This last table argument is semantic. The 32-clause proof translation
still uses ranked comprehension. Deriving arithmetic comprehension
syntactically with only the new existence clause remains open.

```sh
lake build Hstar.Oracle.BoardComplement Hstar.Oracle.ComplementTables
lake env leanchecker Hstar.Oracle.BoardComplement Hstar.Oracle.ComplementTables
lake test
```
