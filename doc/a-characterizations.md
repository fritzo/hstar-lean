# Three characterizations of the type constructor A

**A has an exact order-theoretic specification, a finite algebraic
characterization with a unique solution, and an explicit finite combinatory
implementation. The proofs identify all three in one observational semantics.**
For several particular generators, applying A also produces a closure
directly, without a subsequent closure operation.

## The three characterizations

Let D be the concrete algebra of closed terms modulo contextual observational
equality: two terms are equal when every program context observes the same
convergence behavior. This is the project's H* equality. Every element of D
has a finite closed representative built from S, K, J, and application;
this is what **SKJ** means. The combinators satisfy

```text
S f g x = f x (g x)     K x y = x     J x y = x ⊔ y.
```

Here `⊑` is observational order, `⊔` is binary join, `I x = x` is identity,
`(r ∘ s) x = r (s x)` is composition, and `B r s = r ∘ s`.
The Church pair is `⟨r,s⟩ = λf. f r s`. A retraction/section pair `(r,s)` is
**admissible** when `r ∘ s ⊑ I`; equality and a condition on `s ∘ r` are not
required. The names retraction and section retain this inequality convention.

1. **Order-theoretic: the specified least upper bound.** In the completed
   observation order, A is exactly

   ```text
   A = ⨆ { ⟨r,s⟩ | r ∘ s ⊑ I }.
   ```

   `⨆` denotes the least upper bound. The pairs in this display are embedded
   from D into the completion. The target is the full specified supremum,
   including its comparison with arbitrary completed upper bounds.

2. **Algebraic: the unique solution of a finite universal Horn
   specification.** Finitely many equations, inequalities, and sequent rules
   from Pomagma's `a.theory` uniquely determine A in D. A universal Horn rule
   universally quantifies its variables and infers one atomic conclusion
   from finitely many atomic premises; here the atoms are equations and
   inequalities. A subset of the current rules already suffices.

3. **Constructive: an explicit finite closed SKJ term.**
   `Term.aConstructor` is a concrete term whose denotation, embedded into the
   completion, equals the specified supremum. Its finite program enumerates
   certificates, checks them, and interprets the accepted pairs. The parser,
   checker, compiler, soundness, and observation coverage are all proved;
   the result supplies the implementation itself, beyond host computability.
   `Term.aConstructor_def` equates the name with the explicit term
   `Term.aConstructorBody`; the name is kernel-opaque so that downstream
   proofs never unfold the compiled program.

The exact interfaces are:

| Characterization | Definitions and checked theorems |
| --- | --- |
| All three, as one TFAE | `Behavior.a_tfae`, `Behavior.ASpec`, `Behavior.aSpec_aConstructor` |
| Specified supremum | `Completion.A`, `Completion.A_eq_sSup_terms` |
| Unique algebraic solution | `Behavior.eq_aConstructor_of_aTheory`, `Behavior.embed_eq_A_of_aTheory` |
| Explicit finite implementation | `Term.aConstructor`, `Term.aConstructor_def`, `Completion.aConstructor_eq_A`, `Completion.a_definable` |

`Behavior` and `Completion` above abbreviate the namespaces
`Hstar.Observation.Behavior` and `Hstar.Observation.Completion`.
The [leastness notes](a-leastness.md) give the exact algebraic hypotheses;
the [implementation review](a-review.md) gives the finite witness and checks.
Uniqueness concerns the element of this verified observational algebra;
it is not a claim that the rules characterize every possible combinatory
algebra up to isomorphism.

## A finite algebraic specification

For a candidate a in D, let `Spec(a)` mean the following four clauses:

```text
a f ⊑ f DIV ⊤                              for every f
a B ⊑ I
a (λr s. g (f r s)) ⊑ g (a f)              for every f,g
r ∘ s ⊑ I  ⇒  ⟨r,s⟩ ⊑ a                  for every r,s.
```

`⊤` is the greatest behavior. `DIV` is the greatest strict function, where
strict means sending the least behavior `⊥` to `⊥`. A callback f is a
function supplied with the two pair fields. `Spec` abbreviates specification.

The first three clauses imply `a ⊑ A`; the fourth gives `A ⊑ a`. Conversely,
the intended A satisfies these clauses by its exact pair-observation
semantics. Consequently they characterize precisely the denotation of
`Term.aConstructor`. Writing `⟦T⟧` for the interpretation of a finite term T
in D, the combined result is

```text
Spec(a)  ↔  a = ⟦Term.aConstructor⟧
Completion.embed ⟦Term.aConstructor⟧ = Completion.A.
```

Thus a solution exists and is unique. In Lean, the equality with the
completed supremum is `embed_eq_A_of_aTheory`.
The Horn clauses give an implicit algebraic specification of that element;
the finite term gives an explicit definition of the same element.

The formulation is **first-order in the language of ordered combinatory
algebras**: application is a binary operation and function values are
elements. The displayed lambda abstractions compile to finite combinatory
terms. Quantifying over f or g does not quantify over all set-theoretic
functions on D.

The standard description is a **finite universal Horn characterization**,
or a **finite quasi-equational specification**. Indeed, the order can be
written equationally as `x ⊑ y ↔ x ⊔ y = y`. Quasi-equations are implications
from finitely many equations to one equation; unconditional equations are
the case with no premises. See Burris and Sankappanavar,
[*A Course in Universal Algebra*, V §2, Definition 2.24](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf#page=233).

## Why the algebraic characterization is useful beyond the implementation

The characterizations have different mathematical uses. The supremum states
which pairs A aggregates. The finite term supplies an implementation. The
Horn specification gives a finite collection of laws that can be used in
proofs without expanding that implementation. Proving that this interface
has a unique solution establishes that it captures the intended behavior
fully, rather than describing an approximation to it.

This is an additional theorem about A, beyond exhibiting its program:
finitely many algebraic laws force the full least-upper-bound property.
Compared with the supremum specification, they characterize leastness
without an explicit quantifier over all upper bounds. For example, the
equation `A B = I` is immediately available to a client of the specification;
for the certificate-enumerating implementation it is a global correctness
property, not just one finite computation to reduce.

This is the role of **algebraic specification** and **representation
independence**: clients reason from laws, and any implementation satisfying
those laws supports the same conclusions. Liskov and Wing explain this
separation of behavioral specifications from implementations in
[*Specifications and Their Use in Defining Subtypes*](https://www.cs.cmu.edu/~wing/publications/LiskovWing93a.pdf).
For A, uniqueness strengthens the conclusion: every implementing closed
term has the same contextual behavior.

**Proof complexity** studies a related distinction between what is provable
and how long proofs must be in a particular presentation. Named definitions
and reusable lemmas can change the structure of proofs without changing
the intended meanings. The extension rule discussed in Razborov's
[*Proof Complexity*, §2](https://people.cs.uchicago.edu/~razborov/files/8ecm.pdf)
is a standard example of studying abbreviations as part of a proof system.
The analogy explains why a verified algebraic interface may be much more
useful for deduction than repeatedly unfolding a program. A quantitative
proof-length separation for Pomagma is a further claim, not established by
the characterization theorem.

Thus “more useful for algebraic reasoning” and “a complete behavioral
interface” describe the additional accomplishment precisely. In the intended
semantics the characterizations select the same A. Whether adding the laws
to a particular weaker proof calculus strictly increases its deductive
strength is a separate question about that calculus.

## Arithmetical complexity of the presentation

Universal Horn syntax and the arithmetical hierarchy describe different
things. The former treats equations and order comparisons as atomic. The
latter expands their meaning on natural-number codes of finite terms.

Let `H(c[t],n)` be the decidable statement that the bounded evaluator observes
convergence of term t in program context c with fuel n. A context is a
program with a hole into which t is substituted. Observational comparison is

```text
x ⊑ y  ↔  ∀c,n ∃m. (¬H(c[x],n) ∨ H(c[y],m)).
```

All quantifiers here range over natural-number codes. Hence comparison and
equality are `Π⁰₂` relations: they have a description `∀u ∃v. R(u,v)` with
decidable R. Finite tuples of numbers can be encoded by single numbers.

For the next calculation only, let P and Q be `Π⁰₂` arithmetic predicates,
let R and T be decidable predicates, and let ξ denote their free parameters:

```text
P(ξ) ↔ ∀u ∃v. R(ξ,u,v)
Q(ξ) ↔ ∀w ∃z. T(ξ,w,z).
```

The implication `P(ξ) ⇒ Q(ξ)` is a Boolean combination of `Π⁰₂` predicates,
so it is `Δ⁰₃`, meaning it has both `Σ⁰₃` and `Π⁰₃` descriptions. Here
`Σ⁰₃` means a prefix `∃∀∃`, and `Π⁰₃` means a prefix `∀∃∀`, over a
decidable matrix. Its universal closure has the explicit form

```text
∀ξ,w ∃u,z ∀v. (¬R(ξ,u,v) ∨ T(ξ,w,z)).
```

This is still `Π⁰₃`: the additional universal quantifiers merge with the
leading block. It does not require a fourth block. More generally `Π⁰ₙ`
classes are closed under universal number quantification; see Kevin Kelly's
[arithmetical hierarchy notes, Proposition 1](https://www.andrew.cmu.edu/user/kk3n/recursionclass/12arithcomp.html).

Accordingly, the literal finite Horn specification has a general `Π⁰₃`
upper bound when its observational atoms are expanded. Its unconditional
equations and inequalities alone have `Π⁰₂` upper bounds. These are upper
bounds, not claims of completeness for those hierarchy levels.

There is a further distinction between a presentation and the property it
defines. The characterization theorem identifies the codes satisfying
`Spec` exactly with those denoting `Term.aConstructor`. Equality with that
fixed finite term has a `Π⁰₂` definition. Thus this particular candidate
property also has a `Π⁰₂` description, despite the general `Π⁰₃` bound for
the Horn presentation. The higher-level presentation does not define a
different or more complicated behavior.

## Particular A-generated types are already closures

For a finite type generator `G_t`, write `t = A G_t`. The operator V takes
a behavior to the least closure above it. A **closure** here is an extensive,
idempotent behavior: `I ⊑ t` and `t ∘ t = t`, equivalently `V t = t`.
Its inhabitants are the fixed points `t x = x`.

The following named generators yield closures directly:

| Type t | Generator `G_t` | Checked closure result |
| --- | --- | --- |
| DIV | `Term.k` | `aConstructor_k`, `closure_div` |
| SEMI | `Term.semiTransport` | `rawSemi_eq_semiCandidate`, `closure_semiCandidate` |
| BOOOL | `Term.booolTransport` | `closure_rawBoool` |
| BOOX | `Term.booxTransport` | `closure_rawBoox` |
| MAAYBE | `Term.maaybeTransport` | `closure_rawMaaybe` |
| SUUM | `Term.suumTransport` | `closure_rawSuum` |
| PROOD | `Term.proodTransport` | `closure_rawProod` |

These type names are the project's identifiers. `Term` means `Hstar.Term`,
and theorem names in this table belong to `Hstar.Observation.Behavior`.
In Lean, `closure` implements V. In particular, closure is proved for the
raw A expressions themselves. The five algebraic casts BOOOL, BOOX, MAAYBE, SUUM,
and PROOD additionally preserve binary joins. See the
[polymorphic type proofs](polymorphic-types.md) and
[source-rule review](types-review.md) for exact definitions and further
range, inhabitant, and comparison results. These seven raw types are now
checked exact instances of the [uniform finite polynomial theorem](generic-type-closures.md).
A compiled grammar also adds certified atoms, hereditary arrows, and
recursion within closures. General mixed-variance binding is separate;
arbitrary callbacks `A G` need not yield closures.
