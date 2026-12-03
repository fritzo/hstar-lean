# A simple recursive definition of A

**Status, 2026-11-22: proved, with two seeds.**
`Hstar.ASimpleIdentity.term_eq_A` proves that the identity-seeded term below
denotes the specified completed supremum A. It is the canonical witness:
`Term.aConstructorBody` is `ASimpleIdentity.term`, so
`Completion.aConstructor_eq_A` and `Behavior.a_tfae` use it.
`Hstar.ASimple.term_eq_A` proves the same for the type-raising seed with an
arity test. The axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Definition

Write `⟨x,y⟩ = λk. k x y`, so that `⟨p,y⟩ K = p` and `⟨p,y⟩ (K d) = d y`.

```text
A = Y λa. ⟨I, I⟩
        | a (λr s. ⟨λu. r (u TOP) K | a (λr' s'. r (u (s' BOT)) (K r')),
                     λx y. s ⟨x, y⟩⟩)
```

A is the least behavior that contains one seed pair and is closed under
one operation, *widen*. The operation draws fresh pairs from A itself.
This has the same shape as the dissertation's `Simple`, which uses seeds
together with composition and conjugation.

- **Seed.** The identity pair `⟨I, I⟩`.
- **Section.** Widening stores one more argument in the payload. After n
  widenings, `s_n x y1 ... yn = ⟨...⟨⟨x,y1⟩,y2⟩...,yn⟩`, so a selector
  receives the inner pair and the last field.
- **Decoder.** `r (u TOP) K` reads the payload with TOP in the new field,
  then drops that field.
- **Forwarding check.** `a (λr' s'. r (u (s' BOT)) (K r'))` puts a fresh
  marker in the new field and applies the marker's retraction to that
  field. On a section value it gives `r' (s' BOT) = BOT`. On an operand
  whose field does not forward its variable, it gives TOP. The check
  is the obligation `SEMI (λz. N) BOT` of the
  [generic retraction rule](a-reduction.md).

The type-raising variant replaces the seed by
`⟨λu. u I | DIV (u BOT), λx k. k x⟩`, whose DIV part is an arity test.
The SKJ compilations have 4,289 leaves (identity seed) and 4,837 leaves
(type-raising seed). The earlier width-loop term `AConstructor.term` has
18,924 leaves and also denotes A.

## Proof

Soundness (`embed_fixed_le_A`): if `embed a ⊑ A` and `(r,s)` is
admissible, then the widened pair is admissible:

```text
r+ (s+ x) ⊑ ⟨x,TOP⟩ K | a (λr' s'. ⟨x, s' BOT⟩ (K r')) = x | a (λr' s'. r' (s' BOT)) = x.
```

The last step uses the head rule. Induction on finite unfoldings gives
`embed (fixed operator) ⊑ A`.

Completeness (`A_le_embed_fixed`): the head replay of
`callback_planned_approximation` uses sections only through the `Packing`
interface (`A/BindPacking.lean`). The interface consists of:

- absorbing BOT and TOP selectors;
- a fixed stack after the fields that reads the payload;
- a fixed stack that applies a discriminator to one field;
- a rejection test for heads whose selector lies beyond the width.

`AConstructor.A_le_embed_of_packed` bounds A by any behavior a with a pair
family `⟨R n, sec n⟩ ⊑ a`, for positive widths, such that each `R n`
majorizes the decoder, the rejection tests, and the field probes whose
discriminator is `R m` and whose marker is `sec m BOT`.

The replay rejects a misaligned head in one of two ways. Label widths
lie in a factor-two band (`Label.width_band`).

- **Narrower selector.** The decoder puts TOP in that slot.
- **Wider selector.** The packing's rejection test applies. The flat
  boxes and the type-raising packing use the arity test. The identity
  packing uses a field check whose discriminator is the decoder of a
  positive width. That check places `K d` in the head's selector slot and
  `K` in the slot before, and `decode K = TOP`.

Forwarding checks may likewise use the decoder as their discriminator,
since it kills the marker `sec m BOT` (`Discriminator`).

`ASimpleIdentity.decode_le`, `field_le`, and `decStack_le` prove the bounds
for the identity seed. `ASimple.decode_le`, `arity_le`, and `field_le`
prove them for the type-raising seed. Both proofs induct on the width, and
`pair_le_fixed` places each width instance below the fixed point.

## Consequences

`Hstar/A/Basis.lean` records what the definition says about A itself.

- **Basis.** `A_eq_iSup_widthPair`: A is the join of the pairs
  `(r_n, s_n)` obtained by widening `⟨I, I⟩` n times with `a := A`, and
  `aConstructor_head_le_iff_widthPair` restricts the head rule to them.
- **Widening law.** `aConstructor_widen_le`: `A r s. f r+ s+ ⊑ A f`. It is
  in Pomagma's `a.theory`.
- **DIV is derived.** `aConstructor_k` (`BasicTypes.lean`): `A K = DIV`, though
  the term does not use DIV.
- **Fixed-point clause.** `aSpecFix_iff`: in the Horn specification, the
  admissible-pair clause may be replaced by `F a ⊑ a`, where `A = Y F`.

## Review

```sh
lake build Hstar.A.SimpleIdentity Hstar.A.Simple Hstar.A.Basis
lake env leanchecker --fresh Hstar.A.Definable
lake env lean --run scripts/paper_stats.lean
```

Logs are in `tmp/a-simple-*.log`. The paper presents the definition as
equation `eq:Afp` and the proof in Section `sec:small-a`.

## Variants and evidence

`scripts/a_simple.py` (tested by `scripts/a_simple_test.py`) runs
candidates on Pomagma's affine reducer and compares them with the
generic-pair machine of `scripts/generic_pair_search.py`. The proved terms
are the `inside` (identity seed) and `raise-inside` candidates. A failure
within fuel is only evidence.

```sh
mkdir -p /tmp/asimple && cd /tmp/asimple   # Pomagma writes pomagma.log here
P=$HOME/github/fritzo/pomagma-private/.venv/bin/python
H=$HOME/github/fritzo/hstar-lean
$P -m pytest -q $H/scripts/a_simple_test.py
$P $H/scripts/a_simple.py --candidate raise-inside --samples 300 \
    --balanced-samples 300 --forwarding-samples 1000 --seed 21
```

| Candidate | Seeds | Cases | Hard | Unsound | Missing within fuel |
| --- | --- | --- | --- | --- | --- |
| simple (identity seed, `r' (snd ...)`) | 10, 11, 12, 13 | 10,044 | 533 | 0 | 2 (converge at fuel 300,000) |
| semi-test | 10 | 2,511 | 122 | 0 | 0 |
| raise-inside, inside (both proved) | 21 | 1,611 each | 88 | 0 | 0 |
| flat, raise, raise-no-arity | 1 | 1,111 each | 9 | 0 | 0 |
| inside, nested binders (`--nested-samples`) | 31, 32, 33 | 1,633 | 41 | 0 | 0 |
| simple, nested binders | 31 | 411 | 12 | 0 | 1 (fuel 300,000) |
| self (all sample kinds, nested included; refuted in Lean) | 10, 11, 12, 21 | 6,944 | 354 | 0 | 0 |
| merged (all sample kinds, nested included) | 10, 11, 12, 21 | 6,944 | 354 | 0 | 5 (one checked: converges at fuel 300,000) |
| bot-decoder (all sample kinds) | 21 | 911 | 41 | 0 | 33, all easy (two checked: still missing at fuel 300,000) |
| self-merged, self-merged-raise, shared-merged | 21 | 911 | 41 | 0 | 17, 13 and 2 |

A success is *hard* when the following pairs do not witness it:

- identity, safety, strictness, and lower/K;
- box pairs of widths 1 to 6;
- field pairs of widths 0 to 5 with non-recursive tests.

Nested binders `bind q t. M` run the candidate itself on the inner
callback. A retraction applied to another binder's section must then give
TOP. The identity seed handles both orders: a wider retraction rejects
through its TOP fields, and a narrower one through a field check, as in
the proof.

The `simple` variant also has the identity seed but tests a field by
`r' (snd (r (u (s' BOT))))`. One nested case is still missing for it at
fuel 300,000. Its equality with A is open.

With the forwarding check removed, the nested defect
`r (λz. s BOT (λe. z (s e))) BOT BOT` no longer converges within the
tested fuel.

### Simpler candidates (AS7)

Two smaller variants agree with the generic machine on every random sample. The first is refuted.

- **Self marker** (`self`). **Refuted:** the chain is sound but lies
  strictly below A (`ASelfChain.term_lt_A`, `embed_term_ne_A` in
  `Counterexamples/ASelfChain.lean`). The pair being widened is its own
  marker, so the operator calls `a` once:

  ```text
  T = Y λa. ⟨I, I⟩ | a (λr s. ⟨λu. r (u TOP) K | r (u (s BOT)) (K r),
                               λx y. s ⟨x, y⟩⟩)
  ```

  T is the join of the single chain `W^n ⟨I, I⟩` of exact pairs
  (`unfold_eq_chain`, `retract_exact`). In a pair of width n + 1, slot i
  is checked with marker `s_(n-i) BOT`, a section of a fixed width. But
  `s_(n+1) x y = s_n ⟨x, y⟩`, so a field built from the callback's own
  section can be a well-formed section of the marker's width. The
  callback

  ```text
  f r s = r (λz. s BOT (s BOT BOT | z)) BOT BOT
  ```

  has `r_(n+1)` decode the non-forwarding field to `⟨BOT, BOT⟩`, so
  `f r_n s_n = BOT` for every n and `T f = BOT` (`fixed_callback`). The
  admissible pair `(λu. u TOP K | u BOT (K DIV), λx y. ⟨x, y⟩)` rejects
  the field, so `A f = TOP` (`aConstructor_callback`). A fresh marker
  from `a`, as in the proved term, is a section of another pair and is
  rejected. The random samplers never generated a field that applies the
  callback's section to two arguments, which is why 6,944 samples agreed.
- **Merged decoder** (`merged`). The fresh marker replaces TOP, and the
  decoder and the check become one call:

  ```text
  r+ u = a (λr' s'. r (u (s' BOT)) (λp y. p | r' y))
  ```

  This term has no TOP, which bears on AS4. It is slower: one of its
  missing cases converges only at fuel 300,000.

Ablations: with BOT in place of TOP in the decoder (`bot-decoder`), 33
easy cases fail to converge within fuel 30,000, and
`r (λz. s z z) BOT BOT` still fails at fuel 300,000. Dropping the decoder from
the self-marked chain (`self-merged`) fails on `r (s BOT TOP) BOT BOT`,
because at width one the marker `s_0 BOT` is BOT. A marker drawn once
per widening rather than once per check (`shared-merged`) misses two
cases. All of these are bounded results.

SKJ leaves with the current `Expr.bindAll`: 4,289 (proved), 4,040 (`merged`),
3,241 (`self`). Most of the size comes from the abstraction algorithm:
the retraction step of `self` alone has 1,689 leaves.
