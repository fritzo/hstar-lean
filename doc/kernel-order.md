# Set quantification by program order

A finite program retracts the observation completion onto a copy of
the powerset of the natural numbers, ordered by reverse inclusion.
Composition with the retraction on both sides of an inequality binds a
set variable. A separate construction uses Scott closure to bind
invariants, retaining the correlation between a bound and its test.
These operations act on programs. They cover universal comparisons and
some implications. Arbitrary logical negation and impredicative formula
formation remain open.

## Consequence and failure tests

Kernel inclusion needs only order and composition. Write `BOT` for
divergence, `TOP` for the greatest value and `DIV` for the program
taking every value except `BOT` to `TOP`. Let `p ⊢ q` mean that
`p x = BOT` implies `q x = BOT` for every completed input `x`.
[KernelOrder](../Hstar/Oracle/KernelOrder.lean) proves

```text
p ⊢ q        iff  q ≤ DIV ∘ p
p, q ⊢ r     iff  r ≤ DIV ∘ (p ⊔ q).
```

Here `∘` is composition and `⊔` is join. Two premises hold together
exactly when their join vanishes. For the largest test `H x` vanishing
at `x`, the kernel consists of the values below `x`. The identity
combinator `I` has an especially short test, `H I = Y ∘ SEMI`.
The cast `SEMI` sends inputs outside the ideal of `I` to `TOP`.
On the ideal its output lies below `I`, so its least fixed point
computed by `Y` is `BOT`.

## Both signs of a set

Every set admits a canonical bound and a canonical test. Use the
[Church numeral construction](principal-arithmetic.md), writing
`c n` for the numeral and `observer n` for the program following
its distinguishing argument path. Define

```text
name s   = ⋁ {c n        | n ∈ s}
reject s = ⋁ {observer n | n ∉ s}.
```

The symbol `⋁` denotes arbitrary join in the completion. Then
`reject s (name t) = BOT` exactly when `t ⊆ s`, and
`reject t ≤ reject s` exactly when `s ⊆ t`.
Arbitrary sets need not have finite spellings.

For a pair with `h x = BOT`, the support of `x` is contained in
the set of numerals on which `h` vanishes. These two sets are the
endpoints of the interval of compatible assignments. At `h = H x`
the endpoints agree. This statement concerns membership and does
not order the original pair below a canonical pair.

Theorem `Church.zero_envelope` characterizes the whole positive name
for a kernel. Write `Gᶜ` for the Church guard that compares functions
on all finite Church numerals and `zeros p` for the set on which
`p` vanishes. Then

```text
y ≤ name (zeros p)   iff   ∀ additive h, Gᶜ h ≤ Gᶜ (DIV ∘ p) → h y = BOT.
```

Additivity, including preservation of bottom, lets the test observe
the join of all members. The reverse implication uses the annihilator
of the name as witness.

## A retraction for all sets

The [kernel retraction](../Hstar/Oracle/KernelPower.lean) uses only
the Scott numeral guard `G`, composition `B f g = f ∘ g`, and `DIV`.
Write `J x y = x ⊔ y`. Define

```text
L = G ∘ (B DIV)
extent p = {n | p (Scott n) = BOT}.
```

Here `Scott n` denotes the Scott representation of the natural number
`n`. The program `L` is idempotent and preserves extent. Its fixed
points correspond bijectively to sets. Write `r s` for the unique
fixed point with extent `s`. The proofs construct this point by
composing the negative Church test with the Scott-to-Church encoder
and normalizing. Only the proof of surjectivity needs that construction.

```text
L p ≤ L q               iff  extent q ⊆ extent p
f ∘ L ≤ g ∘ L           iff  ∀ s, f (r s) ≤ g (r s)
f ∘ L ∘ J p ≤ g ∘ L ∘ J p
                        iff  ∀ s ⊆ extent p, f (r s) ≤ g (r s).
```

The last equation uses intersection of extents under join.
These are equivalences in the completion. The right sides quantify
over all sets, even when the programs on the left have finite spellings.
`Kernel.no_complement` rules out a uniform complement program on these
names, even allowing a noncanonical output. Monotonicity would reverse
the required inclusion. An arbitrary formula need not already be a
comparison of two program outputs.

## Binding invariants

A second construction binds a value together with its maximal test.
[KernelBinder](../Hstar/Oracle/KernelBinder.lean) uses `C f x y = f y x`
and defines `M v = (B DIV) ∘ (C B v)`. Thus `M v h x = DIV (h (v x))`.
The operation reflects order. For every binary callback `q`,

```text
q ≤ M v       iff  ∀ x, q (H (v x)) x = BOT
q ≤ M (V f)   iff  ∀ x, f x ≤ x → q (H x) x = BOT.
```

For the second equivalence, enlarge the input to its least invariant
extension `V f x`. Every test vanishing there lies below its annihilator.
Monotonicity then transfers the conclusion back to the original pair.
This works because both arguments of the callback can be enlarged
together. At `v = I` the comparison is equivalent to a single zero
test with the [bound-pair combinator](../Hstar/Oracle/BoundPairs.lean).

Implication can break this enlargement. Every maximal test `h = H x`
satisfies `h (h a) = BOT → h a = BOT`. The consistent pair with
`x = BOT` and `h u = u BOT` fails it at `a = K I`, where `K`
forms constant functions. The intermediate value is `I`, then `BOT`.
See `Kernel.partial_gap`.

## Right adjoints of both pair binders

The comparison that eliminates the bound-pair binder simplifies to
`B DIV`. More generally both pair binders have finite right adjoints.
Write `D` for the binder on pairs with `h x = BOT` and `A` for the
binder on pairs with `r ∘ s ≤ I`. Define

```text
F = (B (Y ∘ SEMI)) ∘ B
R t z = t ⊔ K (K z).
```

The callback `F r s` returns bottom exactly when `r ∘ s ≤ I`, and
top otherwise. Likewise `B DIV h x` tests whether `h x` vanishes.
[BinderResidual](../Hstar/Oracle/BinderResidual.lean) proves

```text
A q ≤ z   iff   q ≤ R F z
D q ≤ z   iff   q ≤ R (B DIV) z
A (R F z)       = z
D (R (B DIV) z) = z.
```

On admissible pairs, the right adjoint is the constant upper bound
`z`. Elsewhere it is unrestricted. At bottom the two tests reduce to
`A q = BOT ↔ q ≤ F` and `D q = BOT ↔ q ≤ B DIV`.
Consequently `DIV ∘ A = H F`.

For an order calculus with monotone application and join, a unit and
a section suffice. For example, from `q ≤ R F (A q)` and `A q ≤ z`
derive `q ≤ R F z`. Conversely apply `A` to `q ≤ R F z` and use
`A (R F z) = z`. Each of the two generating laws has one free variable.
This inference uses ordinary order transitivity and requires the
intermediate terms to be available.

## Compressing initial segments

Precomposition with `J I` closes canonical numeral sets downward.
[ChurchIntervals](../Hstar/Oracle/ChurchIntervals.lean) proves that
`down c = c ∘ (J I)` is extensive, monotone and idempotent, fixes
`V`, and satisfies

```text
c m ≤ down (name s)    iff   ∃ n ∈ s, m ≤ n
c m ≤ down (c n)       iff   m ≤ n.
```

A successful path can skip steps. A path longer than the original
iteration can never succeed. This proof avoids distributing a general
step over joins. In fact `Church.triple_strict` shows

```text
c 0 ⊔ c 1 ⊔ c 2 < down (c 2).
```

The two sides agree on numeral membership. A branching step distinguishes
them by inspecting a joined intermediate value twice. Replacing one by
the other is valid for support-dependent observations only, unless a
separate argument justifies the replacement.

## Verification

Run `lake build Hstar.Oracle.BinderResidual Hstar.Oracle.ChurchIntervals`
and `lake test`. The theorem namespaces are relative to
`Hstar.Observation.Completion`. Pinned statements are in
[Test/Headlines/Oracle.lean](../Test/Headlines/Oracle.lean).
