# Adaptive masks: a candidate arbitrary-rank induction

Status at `06334f8`: this is a paper argument to formalize, **not a proved
normalization or A-definability theorem**. It responds to the
[2026-10-30 advice](advice.md#2026-10-30-commit-06334f8). It replaces the
fixed-width target with a potentially easier sufficient statement. The
fixed-width depth-three question remains open.

## Target

For a finite normal program t with one distinguished free variable h, a
finite normal value S, and any requested rank d, find a finite projection p
of rank d such that

```text
t[h := p S]
```

has a finite full normalization certificate. All other variables remain
neutral. The same p must serve every occurrence of h, including occurrences
beneath binders and in different join branches. This statement is stronger
than the interposed-composite case needed for A.

Only BOT, I, arrows, and composition are used to construct p. Joins in the
source remain allowed. Identity has every rank; composition preserves a
common rank. The construction need not produce a `wideMask d width`.

Two mutually arranged assertions are proposed:

- `Sub(d)`: the substitution statement above, structurally in t.
- `Head(d)`: for a finite normal F and a finite list of normal arguments
  a₁,…,aₖ, find p of rank d such that `(p F) a₁ … aₖ` fully normalizes.

The order is `Head(0)`, `Sub(0)`, `Head(1)`, `Sub(1)`, … . At a fixed rank,
`Sub` uses only proper source subtrees and the already available `Head`
assertion. `Head(d+1)` uses `Sub(d)` and `Head(d)`, on possibly larger
computed normal trees. Thus the proposed measure is rank first, then the
source subtree for `Sub`; it never bounds generated syntax by source size.

## The certificate facts required

The induction needs full computational certificates, with these operations:

1. Normalize a normal tree applied to finitely many BOTs or fresh neutral
   variables. This includes capture-avoiding rigid substitution.
2. Plug completed normalizations of a function and its arguments into a
   completed normalization of their application. Finite reductions can be
   performed in subterms before the final computation. This must preserve
   an appropriate full certificate, not just semantic equality.
3. Insert arbitrary finite eta cuts at selected source nodes of a completed
   computation, returning a new completed certificate. In particular, this
   must support repeated insertion around the marked copies of `p S`.

`NormalComputation.etaCut` currently proves a weaker version of item 3: it
returns a computed finite normal tree with semantic equality, rather than
a target computation certificate. Consequently the following induction
cannot yet be instantiated with the existing theorem. Equality with a
normal denotation alone must not be treated as such a certificate.

The finite `CutProgram`/`CutDecoration` language now has a checked
certificate calculus in `CutNormalization.lean`. Its `project` constructor
retains a new certificate after inserting projection cuts, so this operation
can be repeated. `CutNormalization.decorate` constructs a normal tree under
arbitrary later decorations of the cut-program syntax. Soundness includes
arrow application and partial or complete ignored prefixes. All programs
compile to finite SKJ; primitive projection nodes only retain their syntax.

This supplies repeated certificate refinement in this language. It does
not yet prove the ordinary plugging operation in item 2, closure under fresh
neutral application, or the adaptive substitution induction. The next
implementation attempt generalizes the induction from normal trees to
certificate data, to avoid replacing a program by its semantic normal
representative during construction.

## Head induction

For `Head(0)`, let k be the number of arguments, and use

```text
mₖ F = λz₁ … zₖ. F BOT … BOT.
```

All k supplied arguments are discarded. The remaining computation is F
applied to k BOTs, which normalizes because F is normal. This base does
not require a width large enough to make the result rigid.
`IgnoredMasks.lean::EtaProjection.drop_ignore` now proves the local rule
needed to preserve it through refinement: projection cuts cannot recover
these ignored arguments, and their residual codomain acts effectively on
the remaining normal result. This does not yet supply the full certificate
operations listed above.

For `Head(d+1)` with no arguments, choose I. Otherwise first compute the
normal form T of `F h`, with h a fresh neutral variable. Use `Sub(d)` on
T and a₁, obtaining an a of rank d and a normal form U of `F (a a₁)`.
Use `Head(d)` on U and a₂,…,aₖ, obtaining b of rank d. Then

```text
p = a → b,
(p F) a₁ … aₖ = (b (F (a a₁))) a₂ … aₖ
```

normalizes. Its rank is d+1. Plugging the computations is item 2 above.

## Substitution induction and shared refinement

Maintain one current p and full certificates for every source subtree
already processed. When a recursive call proposes q, refine the shared
head from `p S` to `q (p S)`. At every previously processed source occurrence
of h, this inserts a finite eta cut around the old replacement. Item 3
preserves the previous certificates. All refinements have rank d, so their
composition has rank d.

For a neutral head other than h, normalize its arguments successively at
the current shared head; the rebuilt head is normal. BOT and TOP need no
refinement. Under a lambda, use the renamed S and the same closed projection
syntax. Process both join branches successively, refining the first
branch's certificate when processing the second.

For an occurrence `h t₁ … tₖ`, first normalize all argument subtrees with
one shared p. Compute the normal form of `p S`. `Head(d)` now supplies q
so that `q (p S)` applied to the **currently normalized** arguments
normalizes. Use item 2 to obtain a certificate with the original argument
programs in those positions.

Finally insert q around every marked occurrence of `p S` **inside those
argument programs**. Item 3 preserves this last complete computation.
The head occurrence already has its q. The resulting program is exactly

```text
(q (p S)) t₁[h := q (p S)] … tₖ[h := q (p S)].
```

This ordering matters: merely proving each argument normal after refinement
does not prove the head application normal. The entire head computation
must exist before inserting the cuts in its argument programs. Occurrence
marks come from substitution of h; no equality test on generated source
code is needed.

## Consequence if the certificate induction is completed

For closed normal r,s, apply `Sub(d)` to the normal tree of `r h`, with
`S = s x` normalized at a fresh neutral x. This gives a rank-d projection p
and a full certificate for `r (p (s x))`. Set P = p → p. Idempotence of p
then gives

```text
(P r) ((P s) x) = p (r (p (s (p x)))).
```

The interposed certificate remains usable after replacing the neutral x
by the finite eta expansion/cut `p x`; the final p is another finite cut.
Both components also have computed finite normal forms. If the source
pair is admissible, so is this masked pair; the already proved ranked-mask
context theorem retains any required whole-pair observation once d is
large enough. Identity comparison of the computed normal composite would
then be an effective admission certificate.

This would establish the normalization/density part of the eta-mask route,
without proving fixed-width normalization. A verified finite SKJ enumerator
for the sound certificates would still be needed to prove A definable.

## Bounded prototype

`Search/adaptive_masks.py` implements the proposed choices using a small,
unverified normalizer. It replays the original interposed source after
choosing the projection and checks the projection's rank. The replacement
operation accounts for both the distinguished index and capture avoidance
under binders. The script normalizes both branches before simplifying a
join, and treats BOT and TOP as normal.

Reproduction:

```sh
python3 Search/adaptive_masks.py --count 80 --depth 4 --size 14 --open-terms
```

This run completed 830 cases with no unknown outcomes: six named stress
pairs and 80 random normal pairs at ranks 0–4, plus 80 open substitution
problems at each rank. A larger run reached rank five but hit several
per-normalization budgets and the overall time limit; those are unknown
outcomes. Neither experiment proves termination or density. A cycle would
refute the particular synthesized-mask claim on that input, not A.
