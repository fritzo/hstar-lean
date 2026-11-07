# Conjectures for an operational semantics of A

These conjectures support a planned reduction rule for A in Pomagma's term
reducer. The design is in
`../pomagma-private/doc/type_constructor_design.md`; its literature review is
`../pomagma-private/doc/types_review.md`. The reducer needs rewrite rules
with known soundness direction. Some rules are equations, some are upper
bounds that hold for every admissible pair, and some are lower bounds that
hold for one particular pair. Nothing here is proved unless marked.

Status labels follow [ideas.md](ideas.md):

- **Proved**: checked in Lean, with the theorem named.
- **Checked by hand**: a short calculation given here, not yet in Lean.
- **Hunch**: plausible, but not checked.
- **Incorrect**: refuted, with a counterexample.

## Conventions

`x ⊑ y` is observational order, `⊤` and `⊥` are TOP and BOT, and pairs are
retraction-first. A pair `(r,s)` is admissible when `r ∘ s ⊑ I`. Following
`../pomagma-private/pomagma/theory/a.theory`, `ABIND r s. M` abbreviates
`A (λr s. M)`. A *transport* is a generator g with `g I I = I`; the
polynomial generators and the hereditary positive actions are transports.

The basic tool is the head-context theorem
`AApplications.lean::aConstructor_head_le_iff`:

```text
A f x₁ … xₙ ⊑ z   ↔   ∀ admissible (r,s).  f r s x₁ … xₙ ⊑ z.
```

## 1. Binder laws

**C1.1 (NUWRAP).** `ABIND r s. λy. M = λy. ABIND r s. M`. **Checked by hand.**
By η, the left side equals `λy. A (λr s. λy. M) y`. By the head-context law
this is `λy. A (λr s. M)`. This is the rule
`νX. λy.t → λy. νX. t` of Ahmed, Findler, Siek and Wadler (2011).

**C1.2 (constant body).** If r and s are not free in M, then
`ABIND r s. M = M`. **Checked by hand.** Every pair gives M, and the set of
admissible pairs is nonempty.

**C1.3 (no commutation into arguments).** There are M and a context with two
holes for which `ABIND r s. ⟨M, M⟩ ⊏ ⟨ABIND r s. M, ABIND r s. M⟩` strictly.
**Hunch.** The `⊑` direction is in `a.theory`. Strictness would follow from
the non-directedness of admissible pairs
(`PairJoinObstruction.lean::admissible_pair_sup_counterexample`), because both
copies must share one pair. Neis, Dreyer and Rossberg (2011) describe the
same sharing phenomenon for generating fresh names. A concrete witness is
needed.

## 2. Acceptance by upper-bound rewriting

**C2.1 (upper-bound rules).** For every admissible pair and all y, y₁, y₂:

```text
r (s y) ⊑ y        s y₁ ⊔ s y₂ ⊑ s (y₁ ⊔ y₂)        r ⊑ DIV        s ⊑ ⊤
```

**Checked by hand.** The first is admissibility, the second is monotonicity
of s, and the last two are in `a.theory`.

**C2.2 (acceptance lemma).** Let g be a transport and U a term obtained from
`g r s x` by β-reduction and the rules of C2.1, read left to right as upper
bounds. If `U ⊑ x`, then `A g x = x`. **Checked by hand.** The upper bound
follows from `aConstructor_head_le_iff` with z = x. The lower bound comes from
the pair `(I,I)`, since `g I I x = x`.

Examples, where β-reduction followed by `r (s y) ↝ y` reaches x:

```text
PROOD   r (x (λu v. s (f u v)))     x = λf. f a b       ↝ f a b
Church  r (x (s∘h∘r) (s z))         x = λh z. h (h z)   ↝ h (h z)
```

**C2.3 (normal forms of r/s words).** Orient the rules of C2.1, together
with `rᵢ (sⱼ y) ↝ ⊤` for independent pairs i ≠ j, as a rewrite system on
words in rᵢ and sᵢ. Its normal forms are a composite of sections after a
composite of retractions, or ⊤, and it is confluent and terminating.
**Hunch.** This is the polycyclic monoid of Nivat and Perrot (1970), and the
`ab*` normal form of Girard's dynamic algebra. Henglein (1994, Prop. 25)
proves the analogous negative;neutral;positive factoring for coercions.

**C2.4 (fusion by well-splitness).** Suppose every occurrence of s in a body
M is the argument of exactly one occurrence of r, and every r has such an
argument, so that `M = f (r∘s)` for some f with r, s not free. Then
`ABIND r s. M = f I`. **Checked by hand**, from `a.theory`'s rule
`A (λr s. f (r∘s)) = f I`. The open part is a syntactic criterion that
detects this after copying β-steps. Danos and Regnier's well-splitness
(1993, Def. 4) is the analog. Henglein (1994, §3.3) shows that duplication and
discarding break confluence of related coercion rewriting.

## 3. Rejection

**C3.1 (tamper at head).** If `M = λz⃗. s N⃗`, then `ABIND r s. M = ⊤`. If
`M = λz⃗. rⱼ (sᵢ N) N⃗` for independent bound pairs i ≠ j, then the nested
binder is ⊤. **Checked by hand.** Use the pair `(⊥,⊤)` for the first case.
For the second, use `(⊥,⊤)` for i and `(DIV,⊥)` for j, so that the head
reduces to `DIV ⊤ = ⊤`. Monotonicity in the remaining occurrences finishes
the argument. This is the rule `νX. (v : X⇒?) → blame` of Ahmed et al. (2011).

**C3.2 (tamper in argument position fails).** The rules of C3.1 do not hold
when the offending occurrence is in argument position:
`ABIND r s. λy. y (s M) ⊑ λy. y ⊤ ≠ ⊤`. **Checked by hand**, using the upper
bound `s ⊑ ⊤` of C2.1.

**C3.3 (seed probes are incomplete).** For SEMI's generator
`g r s x h = r (x (s h))` and x = K, each of the seed pairs below gives at
most K, although `SEMI K = ⊤`. **Checked by hand.**

| Pair | `r (K (s h))` | As a function of h |
|---|---|---|
| (I, I) | `λb. h` | K |
| (DIV, ⊥) | `DIV (λb. ⊥) = ⊥` | ⊥ |
| (⊥, ⊤) | ⊥ | ⊥ |
| (C I ⊤, K) | `(λb. K h) ⊤ = K h` | K |
| (λz. z ⊤ ⊤, K ∘ K) | `(λb. K (K h)) ⊤ ⊤ = K h` | K |

Rejection therefore needs either the erasure reduction of
`PolynomialErasure.lean` or other witnesses, such as the `(push,pull)` used
in `ChurchNumeralCast.lean::raw_diagonal_top`. A reducer cannot rely on a
small fixed menu of probes.

## 4. Composition of casts

**C4.1 (image inclusion).** For closures a and b:
`b ⊑ a ⇔ a ∘ b = a ⇔ b ∘ a = a ⇔ range a ⊆ range b`. **Checked by hand.**
Berline (1992, Cor. 4.4) gives the same statement.

**C4.2 (DIV absorbs).** If t is a closure with `t ⊥ = ⊥`, then
`DIV ∘ t = t ∘ DIV = DIV`. **Checked by hand.** `t x ⊒ x` and `t ⊥ = ⊥`
imply that `t x` converges exactly when x does. Moreover t fixes ⊥ and ⊤,
which are the values of DIV.

**C4.3 (arrows compose structurally).** With `a → b = λf x. b (f (a x))`,
`(a → b) ∘ (c → d) = (c ∘ a) → (b ∘ d)`. **Checked by hand** by β. If
`range a ⊆ range c` and `range b ⊆ range d`, then
`(a → b) ∘ (c → d) = a → b` by C4.1.

**C4.4 (arrow covariance).** If `range a₁ ⊆ range a₂`, then
`range (a₁ → b) ⊆ range (a₂ → b)`. **Checked by hand.** If `f = b ∘ f ∘ a₁`,
then `(a₂ → b) f = b ∘ f ∘ a₁ ∘ a₂ = b ∘ f ∘ a₁ = f`. This is the covariance
noted by Scott and by Findler and Blume (2006, Thm. 1).

**C4.5 (meet of polynomial signatures).** Extend signatures to *partial*
signatures, whose handler slots may lack a constructor. For partial
signatures σ and τ with the same number of slots, define `σ ⊓ τ` by keeping
the slots where both have the same arity, and making all other slots absent.
Then `Polynomial.raw σ ∘ Polynomial.raw τ = Polynomial.raw (σ ⊓ τ)`, and a
signature with every slot absent gives DIV. Signatures with different numbers
of slots compose to DIV. **Hunch.** This would subsume the coercion rules
`SEMI ∘ BOOOL = DIV`, `SEMI ∘ PROOD = DIV`, and `SUUM ∘ PROOD = DIV`, with
`SUUM ∘ MAAYBE` sharing the INR slot. Thatte (1990) and Siek and Wadler
(2010) give the same meet construction for casts.

**C4.6 (stacked closures and intersection).** For closures a and b, `a ∘ b`
is a closure iff `a ∘ b = P a b = V (a ⊔ b)`. **Checked by hand.** If
`x = a (b x)`, then `x ⊑ b x ⊑ a (b x) = x`, so x lies in both ranges.
Closures are determined by their ranges, and the fixed points of `P a b` are
exactly the common fixed points.

For arrows, `(a → b) ∘ (c → d) = (c ∘ a) → (b ∘ d)` by C4.3. This is a
closure whenever `c ∘ a` and `b ∘ d` are closures, by `IsClosure.arrow`
(**Checked by hand**). Which pairs of polynomial codes compose to a closure
is the content of C4.5 (**Hunch**). Mixed pairs, such as an arrow code
composed with a polynomial code, are open.

## 5. Type passing through V

**C5.1 (closure version of λβp).** With p := V: `V V = V`, `V x` is a closure
for every x, and `V x = x` for every closure x. **Proved** in part: `V V = V`
is `BasicTypes.lean::closure_universe`. The other two follow from the
characterization of `V f x` as the least y with `x ⊑ y` and `f y ⊑ y`,
together with the closure properties of V in
[the closure notes](closures.md). The remaining step is collecting them into
one interface.

**C5.2 (Amadio–Longo soundness with closures).** Define

```text
⟦∀x:A. B⟧ = λz t. (λx. ⟦B⟧) (⟦A⟧ t) (z (⟦A⟧ t))
```

and interpret type variables as closures. Then `Γ ⊢ a : A` implies
`⟦A⟧ ⟦a⟧ = ⟦a⟧` for System F, and for the Calculus of Constructions with
Type:Type. **Hunch.** Berardi (1991, Thm. 1.3.4) states this for λβp, where
types are retractions. Berline (1992, Lemma 5.4d) shows that closures are
closed under → and ∀ in extensional models.

**C5.3 (no data correctness).** Under C5.2, the type
`∀α. (α → α) → α → α` has inhabitants that are not Church numerals.
**Hunch.** Berline (1992, §5) notes this for retraction models; it is the
reason A, not V, is the route to exact Church types. It should be compared
with the open `TypedOutputCover` premise in
[hereditary casts](hereditary-casts.md).

**C5.4 (no universal retraction).** No closed SKJ term p satisfies
`p p = p`, `p x ∘ p x = p x` for all x, and `p x = x` for every idempotent x.
**Hunch.** Ershov's non-extensive retractions rule this out in Pω. Join is
parallel-or, which is not stable, so Berardi's stable construction does not
apply. This would explain formally why A quantifies over pairs rather than
retractions.

## 6. Orthogonality

**C6.1 (ranges of closures as biorthogonals).** For each closure t, its range
is closed under the biorthogonal of convergence tests:
`range t = (range t)⊥⊥`, where `x ⊥ c` means that context c applied to x
diverges. **Hunch.** Pitts's ⊤⊤-closure (2000) and Girard's weak types (1995)
suggest this. The converse, that every ⊥⊥-closed definable set is the range of
a definable closure, would characterize which types A can reach.

## References

- Amal Ahmed, Robert Bruce Findler, Jeremy Siek, Philip Wadler (2011).
  "Blame for all". POPL.
- Stefano Berardi (1991). "Retractions on dI-domains as a model for
  Type:Type". Information and Computation 94.
- Chantal Berline (1992). "Rétractions et interprétation interne du
  polymorphisme". RAIRO Theor. Inform. Appl. 26(1).
- Vincent Danos, Laurent Regnier (1993). "Local and asynchronous
  beta-reduction". LICS.
- Robert Bruce Findler, Matthias Blume (2006). "Contracts as pairs of
  projections". FLOPS.
- Jean-Yves Girard (1995). "On geometry of interaction". Proof and
  Computation.
- Fritz Henglein (1994). "Dynamic typing: syntax and proof theory". Science
  of Computer Programming 22(3).
- Georg Neis, Derek Dreyer, Andreas Rossberg (2011). "Non-parametric
  parametricity". JFP 21(4–5).
- Maurice Nivat, Jean-François Perrot (1970). "Une généralisation du monoïde
  bicyclique". C. R. Acad. Sci. Paris.
- Andrew Pitts (2000). "Parametric polymorphism and operational
  equivalence". MSCS 10.
- Jeremy Siek, Philip Wadler (2010). "Threesomes, with and without blame".
  POPL.
- Satish Thatte (1990). "Quasi-static typing". POPL.
