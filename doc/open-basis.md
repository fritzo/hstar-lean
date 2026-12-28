# Open arithmetic over a finite combinatory basis

One discharge rule and 61 parameterized facts interpret full second-order
arithmetic in any algebra satisfying eleven equations. The theorem
`Hstar.Power.basis_translation` uses no extensionality, semantic equality
oracle or order premises. The observation completion is a model, and
`Hstar.Power.basis_sound` gives truth of the resulting closed sentences.
These results establish a lower bound. They do not measure proof search.

This version of [uniform discharge](open-sections.md) trades closed seeds
for facts with at most two free variables. A forward engine can match them
on terms already present. The number of premise occurrences across the
61 cases falls from 141 to 98. A single proof can use each case many times
or omit it entirely, so this count measures the presentation only.

## The equations used by the translation

Eight familiar equations cover the ordinary term operations. Write
application by juxtaposition, composition by `∘`, and pointwise application
by `f * g`, meaning the function sending `t` to `f t (g t)`. The symbols
`I`, `K`, `CI` and `PAIR` denote identity, constant formation, reverse
application and Church pairing. Write `⟨x,y⟩ = PAIR x y`.

```text
x ∘ I         = x                 CI x y       = y x
(x ∘ y) ∘ z   = x ∘ (y ∘ z)       ⟨x,y⟩ f       = f x y
(x * y) ∘ z   = (x ∘ z) * (y ∘ z) K x y        = x
K x ∘ y       = K x               I x          = x
```

The pair equation also follows from its two-variable abstraction.
Write `T a b c = a c b` for exchanging the last two arguments.
Applying `T (PAIR x) f = f x` to `y` gives `PAIR x y f = f x y`.

Three more equations move substitutions through projections and binders.
Write `L = CI K`, `R = CI (K I)`, and `[x,y] = (PAIR ∘ x) * y`.
The helper `U x t u = x ⟨u,t⟩` binds a fresh first component.
It has the explicit expression `U x = C ((B x) ∘ PAIR)`, where
`C f a b = f b a` and `B f g = f ∘ g` (`Basis.unc_apply`).

```text
L ∘ [x,y]   = x
R ∘ [x,y]   = y
U x ∘ y     = U (x ∘ [L,y ∘ R])
```

The last equation says exactly how to leave the bound variable alone
while substituting into the environment. The proof of `Basis.frame`
gets substitution through a binary syntax node by associativity and
distribution of pointwise application. Constants need only the fourth
equation. No equation describing arithmetic syntax is assumed.
The tag values and literal payloads are parameters of the algebra.
Soundness uses their particular separating interpretation in
`Basis.concrete`. An arbitrary algebra need not distinguish them.

## One rule with premises

Use a unary predicate `H`. A fact with premises `a,b` and conclusion
`v` has the form `H ⟨a,⟨b,K v⟩⟩`. The rule consumes one premise.

```text
H (K a)    H ⟨a,r⟩
------------------
H r
```

Every label supplies the fact obtained by folding pairing over the inputs
of `Basis.reduced`, ending at the constant of its output. The parameters
are two arbitrary elements of the algebra. Reindexing is now ordinary
instantiation of a universally quantified fact. This changes where the
work occurs. Matching a large fact can be expensive, and the residual
pairs in a proof must be available. A direct Horn clause can instead
be used for any case where intermediate pairs cost too much.
`Basis.reduced_valid` and `Basis.recover` justify that alternative directly.

## Which guards disappear

Transitivity requires only two sequents. In the concrete model a sequent
already witnesses the context and its two expressions. Similarly a typing
judgment witnesses the context and its expression. The lemmas
`seq_fields` and `fits_fields` extract these witnesses even when the
initial parameters range over arbitrary completed values. No projection
from a composite expression to an arbitrary putative subexpression is
assumed. For instance the quantifier adjunction rule retains checks when an expression occurs only after shifting.

`Basis.labels_cover` checks coverage of the finite label list, and
`Basis.premise_counts` computes both counts by reduction.
`Basis.Closed.expand` recovers the original ground rules. In the other
direction `Basis.checked` validates the shortened facts and discharge
in the completion. Thus the translation and its soundness have separate
proofs, with no use of completeness of the equational basis.

Run `lake build Hstar.Oracle.OpenBasis` followed by
`lake env leanchecker Hstar.Oracle.OpenBasis` to replay the module.
