# Compiling a finite action by argument substitution

Every explicitly finite monoid has a faithful representation by finite
programs. Composition holds on **all** program inputs. Unequal elements
give incomparable programs in both directions, with explicit finite
tests. We can also translate any action on a Lean type, even an infinite
one, provided we account for the cost of changing the data representation.

A monoid is a type of operations with an associative product and an
identity `1`. An action on a type `X` assigns an operation on `X` to each
element `a`, written `x ↦ a • x`. The product `a * b` acts by first
applying `b`, then `a`.

## How the programs work

Treat data as a function of a consumer. Write `n` for the number
of elements of the monoid, `e` for an enumeration with inverse, and
`p` for any encoding of `X` by finite terms. Use juxtaposition for
application, `∘` for composition and `I` for identity. Indices start
at zero.

```text
tuple xs k     = k (xs 0) ... (xs (n-1))
orbit x        = tuple (λi. p (e i • x))
shift a i      = inverse_e (e i * a)
rename u k x0 ... x(m-1) = k x(u 0) ... x(u (n-1))
select u t k   = t (rename u k)
act a          = select (shift a)
```

An argument substitution `u` can pick from `m` available positions
with repetition or omission. The [general laws](../Hstar/Oracle/ReindexLaws.lean)
work even on consumers and data that carry no type information.
`read i` supplies the consumer selecting position `i`.

```text
select id = I
select u ∘ select v = select (v ∘ u)
read i ∘ select u = read (u i)
select u (tuple xs) = tuple (xs ∘ u)
```

Two reversals of composition give the original order. Hence
[RegularAction](../Hstar/Oracle/RegularAction.lean) obtains

```text
act 1 = I
act a ∘ act b = act (a * b)
act a (orbit x) = orbit (a • x)
read (inverse_e 1) (orbit x) = p x
```

The first two statements use no source encoding. The next two connect
those statements to source values. The translation builds a tuple of
**all** images in Lean. If a program implementing that change on
independently supplied inputs is needed, it must be provided separately.
This distinction matters for [reversal](machine-replay.md), where an
unrestricted equation about the original operation would be false.

## Faithfulness and shortcuts

One differing position is a finite separator. Feed the programs a
tuple whose selected entry is the greatest program `TOP` and whose
remaining entries are the least program `BOT`. Then ask for the
disputed position. Swapping the roles of the two programs gives the
other failure. [ReindexSeparation](../Hstar/Oracle/ReindexSeparation.lean)
checks these deductions. Thus all `m^n` selections from `m` positions
to `n` positions are distinct. Materializing arbitrary substitutions
can be expensive even though one substitution is simple.

[ActionTable](../Hstar/Oracle/ActionTable.lean) gives a certified
theory consisting of `Direct.equations` and `Spine.rules`. The theorem
`exact_table` reflects equality and failure of order exactly for the
compiled monoid elements, since right multiplication is distinguished
at the identity. `conservative` eliminates any chosen list of ground
multiplication equations over the conversion equations alone.

## The syntax budget

A shared quadratic budget suffices for all multiplication equations.
Count distinct application subterms of the raw substitution, constant
and join calculus. Exclude the common subterms of identity, composition
and argument exchange. This counts expressions before any mergers.

* The [common library](../Hstar/Oracle/ActionBudget.lean) for arity
  `n` costs at most `1 + 2n + n(5n + 2)`. It includes projections,
  argument distribution and the partial applications for each column.
* [Each substitution](../Hstar/Oracle/ActionWidth.lean) adds at most
  `2n + 1` subterms. All `n` operations therefore fit in
  `7n² + 5n + 1` beyond the common base.
* [ActionTableWidth](../Hstar/Oracle/ActionTableWidth.lean) proves that
  adding **both sides of all multiplication equations** costs at most
  `9n² + 5n + 1` in total beyond that base.

This is an upper bound on the syntax required to state a table. It
omits the proof intermediates used to derive it, the data tuples,
and any surrounding experiment. It predicts neither enumeration
order nor saturation time.

## Review

Use the namespace `Hstar.Observation.Completion.Reflection.Work.Action`.

```sh
lake build Hstar.Oracle.ActionTable Hstar.Oracle.ActionTableWidth
```
