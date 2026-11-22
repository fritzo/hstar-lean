# A simpler recursive definition of A

**Status, 2026-11-22: candidate.** It is sound by a short argument below.
Completeness (`A ⊑ Asimple`) is conjectured, with no Lean proof yet.
Bounded experiments agree with the generic-pair machine on every tested
observation. The goal is a short, readable definition for the paper's
code listing, replacing the width loop of `Term.aConstructor`.

## Definition

Write `⟨x,y⟩ = λk. k x y`, `fst p = p K`, `snd p = p (K I)`, and
`a r s. M` for `a (λr s. M)`.

```text
Asimple = Y λa. ⟨I, I⟩
              | a r s. ⟨ λu. fst (r (u TOP)) | (a r' s'. r' (snd (r (u (s' BOT))))),
                         λx y. s ⟨x, y⟩ ⟩
```

Equivalently, Asimple is the least a containing the identity pair and
closed under one operation, *widen*, which uses a itself:

```text
widen (r, s) = ( λu. fst (r (u TOP)) | check (snd ∘ r ∘ u),   λx y. s ⟨x, y⟩ )
check f      = a r' s'. r' (f (s' BOT))
```

This has the same shape as the dissertation's `Simple`, which is seeds
plus composition and conjugation. Here there is one seed and one operation.

## Reading the definition

- **Section.** Widening makes the section absorb one more argument into
  its payload: `s_n x y1 ... yn = ⟨...⟨⟨x,y1⟩,y2⟩...,yn⟩`. A wide section
  is a stand-in for the generic pair's fresh atom: a callback that applies
  `s x` to fewer than n+1 arguments cannot tell it from TOP.
- **Decoder.** `fst (r (u TOP))` reads the payload with TOP in the new
  field. This is the payload `N0[TOP/z]` of the generic retraction rule in
  [the generic pair](a-reduction.md).
- **Forwarding check.** `check f` is BOT when `f` forwards a fresh marker
  and TOP otherwise. At `a = A` it agreed with Pomagma's `SEMI f BOT` on
  300 random closed `f`, and `SEMI f BOT` is BOT iff `f ⊑ I`
  (`rawSemi_cases`). So the retraction accepts u only if the new field
  `snd ∘ r ∘ u` lies below the identity. This is the obligation
  `Oi = SEMI (λzi. Ni) BOT` of the generic rule. The check is recursive
  because the fresh pair `(r', s')` comes from a itself, so defects nested
  under eta-expansions are found by wider pairs.
- **No arity test.** An operand with the wrong number of fields leaves a
  projection, K or K I, in a field slot, and the forwarding check rejects
  it. This was observed experimentally; see the proof obligations below.

Compared with the paper's operator (Section `sec:small-a`), widen
replaces the five-argument width loop, the per-index field tests
`F_{n,i}`, the decoder `D_n`, and the arity test `E_n`. In de Bruijn form
Asimple has 73 tokens. The flat operator truncated at width 4 already
has 427.

## Soundness: Asimple ⊑ A

Let `(r,s)` be admissible. Then the widened pair is admissible. By
monotonicity,

```text
r+ (s+ x) = fst (r (s ⟨x,TOP⟩)) | (A r' s'. r' (snd (r (s ⟨x, s' BOT⟩))))
          ⊑ fst ⟨x,TOP⟩         | (A r' s'. r' (s' BOT))
          = x | BOT.
```

The last step uses the head rule, since `r' (s' BOT) ⊑ BOT` for every
admissible pair. The head rule and (Pair) then give
`A (λr s. widen (r,s)) ⊑ A`, and (Pair) gives `⟨I,I⟩ ⊑ A`. So A is a
prefixed point of the monotone operator, and Asimple, its least fixed
point, lies below A.

## Completeness obligations

The paper's equality proof should transfer. Each obligation below would
be a Lean waypoint.

1. **Nested approximation.** Restate `callback_planned_approximation`
   for nested sections. A successful generic run should be replayed by
   one pair `(s_n, decoder | finitely many safe probes)`. The replay uses
   the section only through convergence of partial applications and
   through its decoder and field selectors, and the nested and flat
   encodings agree on both. One route is to abstract the existing
   replay over a section-family interface.
2. **Rejection by forwarding.** The flat witnesses use the arity probe
   `E_n`. Prove that the nested forwarding checks bound every arity
   rejection. If this is hard, use the `raise` variant below, which keeps
   an explicit arity test at the cost of one DIV term.
3. **Induction.** As in the paper, assume `Phi(a) ⊑ a`. Induct on probes
   to show that the width-n nested retraction of a bounds each witness.
   Then trace coverage gives `A ⊑ a`.

## Evidence

The reusable harness is `scripts/a_simple.py`, tested by
`scripts/a_simple_test.py`. It compiles candidates to Pomagma's affine
reducer and compares `Asimple (λr s. body)` with the generic-pair
machine of `scripts/generic_pair_search.py`. A bounded convergence is
real. A failure within fuel is only evidence. A success is called *hard*
when no fixed easy pair witnesses it: identity, safety, strictness,
lower/K, box pairs of widths 1 to 6, and field pairs of widths 0 to 5
with non-recursive tests.

```sh
mkdir -p /tmp/asimple && cd /tmp/asimple   # Pomagma writes pomagma.log here
P=$HOME/github/fritzo/pomagma-private/.venv/bin/python
H=$HOME/github/fritzo/hstar-lean
$P -m pytest -q $H/scripts/a_simple_test.py
$P $H/scripts/a_simple.py --samples 500 --depth 4 \
    --balanced-samples 500 --forwarding-samples 1500 --seed 10
```

The defaults are fuel 30,000 and complexity 1e7. Results:

| Candidate | Seeds | Cases | Hard | Unsound | Missing within fuel |
| --- | --- | --- | --- | --- | --- |
| simple | 10, 11, 12, 13 | 10,044 | 533 | 0 | 2 (both converge at fuel 300,000) |
| semi-test | 10 | 2,511 | 122 | 0 | 0 |
| flat, raise, raise-no-arity | 1 | 1,111 each | 9 | 0 | 0 |

The forwarding bodies are `r (λz1 ... zn. s P F1 ... Fm) BOT BOT`, with
fields from a grammar of near-forwarders. These include nested
eta-defects, swaps, cancellations and arity mismatches. Ablations:

- With the forwarding check removed (`no-forwarding`), the nested
  defect `r (λz. s BOT (λe. z (s e))) BOT BOT` no longer converges
  within the tested fuel.
- Dropping the arity test from the type-raising base (`raise-no-arity`)
  changed no verdict, including 36 pure arity mismatches followed by
  BOT arguments. The identity base `⟨I,I⟩` has no arity test.
- Testing with the `SEMI` atom (`semi-test`) is a cross-check of the
  reading of `check` above.
