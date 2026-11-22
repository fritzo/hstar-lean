# A simple recursive definition of A

**Status, 2026-11-22: proved.** `Hstar.ASimple.term_eq_A` proves that the
term below denotes the specified completed supremum A. It is now the
canonical witness: `Term.aConstructorBody` is `ASimple.term`, so
`Completion.aConstructor_eq_A` and `Behavior.a_tfae` use it. The axioms
are `propext`, `Classical.choice`, and `Quot.sound`.

## Definition

Write `⟨x,y⟩ = λk. k x y`, so that `⟨p,y⟩ K = p` and `⟨p,y⟩ (K d) = d y`.

```text
A = Y λa. ⟨λu. u I | DIV (u BOT), λx k. k x⟩
        | a (λr s. ⟨λu. r (u TOP) K | a (λr' s'. r (u (s' BOT)) (K r')),
                     λx y. s ⟨x, y⟩⟩)
```

A is the least behavior that contains one seed pair and is closed under
one operation, *widen*. The operation draws fresh pairs from A itself.
This has the same shape as the dissertation's `Simple`, which uses seeds
together with composition and conjugation.

- **Seed.** The type-raising pair `λx k. k x`, with retraction
  `λu. u I | DIV (u BOT)`. The DIV part is an arity test.
- **Section.** Widening stores one more argument in the payload. After n
  widenings, `s_n x y1 ... yn k = k ⟨...⟨⟨x,y1⟩,y2⟩...,yn⟩`.
- **Decoder.** `r (u TOP) K` reads the payload with TOP in the new field,
  then drops that field.
- **Forwarding check.** `a (λr' s'. r (u (s' BOT)) (K r'))` puts a fresh
  marker in the new field and applies the marker's retraction to that
  field. On a section value it gives `r' (s' BOT) = BOT`. On an operand
  whose field does not forward its variable, it gives TOP. The check
  is the obligation `SEMI (λz. N) BOT` of the
  [generic retraction rule](a-reduction.md).

The SKJ compilation has 4,837 leaves. The earlier width-loop term
`AConstructor.term` has 18,924 leaves and also denotes A.

## Proof

Soundness (`embed_fixed_le_A`): if `embed a ⊑ A` and `(r,s)` is
admissible, then the widened pair is admissible:

```text
r+ (s+ x) ⊑ ⟨x,TOP⟩ K | a (λr' s'. ⟨x, s' BOT⟩ (K r')) = x | a (λr' s'. r' (s' BOT)) = x.
```

The last step uses the head rule. Induction on finite unfoldings gives
`embed (fixed operator) ⊑ A`.

Completeness (`A_le_embed_fixed`): the head replay of
`callback_planned_approximation` now uses sections only through the
`Packing` interface (`ABindPacking.lean`). The interface consists of:

- absorbing BOT and TOP selectors;
- a fixed stack after the fields that reads the payload;
- a fixed stack that applies a discriminator to one field.

The flat field boxes are the default instance. `ASimplePacking.lean`
gives the nested sections, with stacks `I K^n` and
`I K^(n-1-i) (K d) K^i`. `AConstructor.A_le_embed_of_packed` bounds A by
any behavior a with a pair family `⟨R n, sec n⟩ ⊑ a` such that each
`R n` majorizes three things:

- the decoder;
- the arity test `DIV (u TOP^n BOT)`;
- the field probes whose discriminator is `R m` and whose marker is
  `sec m BOT`.

`ASimple.decode_le`, `arity_le` and `field_le` prove these bounds for the
retractions of the recursive term, by induction on the width.
`pair_le_fixed` places each width instance below the fixed point.

## Review

```sh
lake build Hstar.ASimple
lake env leanchecker --fresh Hstar.ADefinable
lake env lean --run scripts/paper_stats.lean
```

Logs are in `tmp/a-simple-*.log`. The paper presents the definition as
equation `eq:Atm` and the proof in Section `sec:small-a`.

## Variants and evidence

`scripts/a_simple.py` (tested by `scripts/a_simple_test.py`) runs
candidates on Pomagma's affine reducer and compares them with the
generic-pair machine of `scripts/generic_pair_search.py`. The proved term
is the `raise-inside` candidate. A failure within fuel is only evidence.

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
| raise-inside (proved), inside | 21 | 1,611 each | 88 | 0 | 0 |
| flat, raise, raise-no-arity | 1 | 1,111 each | 9 | 0 | 0 |
| inside, nested binders (`--nested-samples`) | 31, 32, 33 | 1,633 | 41 | 0 | 0 |
| simple, nested binders | 31 | 411 | 12 | 0 | 1 (fuel 300,000) |

A success is *hard* when the following pairs do not witness it:

- identity, safety, strictness, and lower/K;
- box pairs of widths 1 to 6;
- field pairs of widths 0 to 5 with non-recursive tests.

Nested binders `bind q t. M` run the candidate itself on the inner
callback. A retraction applied to another binder's section must then give
TOP. The identity seed handles both orders by choosing the outer or the
inner pair wider, so its widths must adapt to the observation.

The identity seed `⟨I, I⟩` without an arity test agrees with the generic
machine on every tested case of the `inside` variant. An arity-mismatched operand leaves K or K I
in a field slot, and the forwarding check rejects it. Its proof is open
as task AS2 in [todo.md](todo.md). The pointwise bound used above fails
for it. With the forwarding check removed, the nested defect
`r (λz. s BOT (λe. z (s e))) BOT BOT` no longer converges within the
tested fuel.
