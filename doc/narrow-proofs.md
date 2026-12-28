# Strong proof systems with narrow proofs

How much logical strength can small Horn rules provide, and how many
intermediate terms do their proofs require? The [rule schemes](horn-schemes.md)
record three candidate calculi. This note separates their semantic results
from questions about proof search.

## Strength and proof width

We study the observational
order of programs. In the pure lambda-join calculus $\mathrm{SKJ}$,
$S$ shares an argument, $K$ returns its first argument and $J$ takes a
nondeterministic join. Write $I$ for the identity, `BOT` for divergence
and `TOP` for error. Write $x\sqsubseteq y$ when every successful
observation of $x$ also succeeds on $y$. The theory $H^*$ identifies
programs indistinguishable by these observations. The order completion
also admits noncomputable elements. See [comparison on codes](quoting-oracle.md).

We distinguish three questions about strength. Which numerical
functions have *some* implementation we can certify? Which statements of
another theory can we translate and prove? Given a *particular* program
found by conjecture search, which inequalities
about it can we derive? An interpretation of classical second-order
arithmetic is a benchmark for the second question. Using it for the third
requires a proof connecting its conclusions to program behavior.

### What saturation costs

A saturation procedure stores equivalence classes of terms, called E-classes. One class
can serve many proof steps. A long chain can therefore be cheap when its
intermediate terms are already present. Even a single application of a
short rule can require a rare intermediate term outside the current
survey. See [proof complexity](proof-complexity.md).

We aim for at most three free variables in each rule. Bracket abstraction
can trade a variable for combinator structure in an unconditional equation.
This bounds individual matches and leaves the size of a whole proof open.

Compare candidate rules on the same goals and starting database. For a
goal $q$, a Horn theory $T$ and a starting database $D$, use this working
measure of proof width. For a finite derivation $\pi$ of $q$, let
$E_D(\pi)$ contain the E-classes of all terms and subterms the proof
needs, identified using the equalities already known in $D$. Count a
shared class once. A witness proof gives an upper bound on the minimum
number of additional classes needed.

$$
w_{D,T}(q)=\min_{\pi\ \mathrm{proves}\ q\ \mathrm{from}\ D,T}
  \left|E_D(\pi)\setminus E(D)\right|,
\qquad E(D)=\{\text{E-classes already present in }D\}.
$$

### Choosing rules for proof search

Width is a proxy for space. It leaves out the cost of matching a rule,
the other facts produced during saturation and the probability that a
survey will contain the witnesses. A comparison should record the terms
supplied by hand, the classes added, and whether saturation derives the
goal from the original database alone. The examples below identify
intermediate terms. Minimum widths and discovery rates remain open.

We prefer idiomatic rules when they let existing deductions do more work.
For example, expressing a conclusion as an ordinary order fact lets
transitivity and monotonicity carry it into other contexts. An auxiliary
predicate earns its cost when it avoids repeated structure or records a
condition that the order cannot conveniently express. The practical test
is whether another proof can use the result.

| Approach | What a proof delivers | Intermediate objects to account for |
|---|---|---|
| Fixed-point fusion | An order bound on a recursive computation | A common step and two closure applications |
| Finite numeral induction | An order bound on specified programs at every finite numeral | Guarded observations and a shared successor step |
| Restricted recursion | Comparison at accessible inputs | Call mask, guarded step and a shared fixed point |
| System F | A program certified at a polymorphic type | Type families, substitutions and paired certificates |
| Second-order arithmetic | A theorem in the interpreted logic | Formulas, logical axiom instances and substitutions |

## Comparing observations by fixed-point induction

Write $\circ$ for composition and `BOT` for divergence.
Let $f$ be a recursive step, $a$ an observation and $g$ a step
on observed values. Write $V\,g\,x$ for the least $g$-closed upper bound
of $x$, and $Y\,f$ for the least fixed point of $f$. The two directions
of fixed-point fusion share the same intermediate term.

$$
\frac{a\circ f\sqsubseteq g\circ a}{a(Y f)\sqsubseteq V g(a\,\mathrm{BOT})}
\qquad
\frac{g\circ a\sqsubseteq a\circ f}{V g(a\,\mathrm{BOT})\sqsubseteq a(Y f)}.
$$

For the upper bound, start at $a\,\mathrm{BOT}$ and induct on the
finite approximations to $Y\,f$. Each step stays below the closure.
For the lower bound, $a(Y\,f)$ contains the seed and is already closed
under $g$. [Fusion.lean](../Hstar/Oracle/Fusion.lean)
proves both inequalities in the order completion. Neither direction
requires $a$ to be strict or additive.

To compare $a$ with another observation $b$, find a common $g$ satisfying
$a\circ f\sqsubseteq g\circ a$ and $g\circ b\sqsubseteq b\circ f$.
The base inequality $a\,\mathrm{BOT}\sqsubseteq b\,\mathrm{BOT}$ then gives

$$
a(Y\,f)\ \sqsubseteq\ V\,g\,(a\,\mathrm{BOT})
\ \sqsubseteq\ V\,g\,(b\,\mathrm{BOT})\ \sqsubseteq\ b(Y\,f).
$$

This factors a four-variable induction principle into two three-variable
rules and monotonicity. For a recursive cast $t=Y\,f$ and programs $u,v$,
choose $a=B\,u$ and $b=B\,v$, where $B$ is composition. The conclusion
is $u\circ t\sqsubseteq v\circ t$. The step $g$ now acts on functions.
Finding a small such step for a concrete cast remains a search problem.

### Where constructor cases suffice

The Scott numeral casts illustrate a separate case principle. Write
$\bot$ for divergence and $\top$ for the greatest element, the error value.
For pure behaviors the [range theorem](../Hstar/Num.lean)
for `NUM` reduces comparison to bottom, zero $K$ and every `SUCC`
output, including the error value. The successor premise already contains
the entire recursive comparison on that branch.

The raw cast `NUUM` preserves joins. In particular it fixes
$K\sqcup\mathrm{INR}\,\mathrm{BOT}$, a mixture of zero and a successor.
Write $I$ for identity and define

$$
u(x)=x\,(x\,\mathrm{BOT}\,(K\,I))\,\mathrm{BOT},
\qquad v(x)=x\,\mathrm{BOT}\,\mathrm{BOT}.
$$

These observers agree at both extremes, at $K$, on every raw successor
and on every `SUCC` output. On the mixture $u$ returns $I$ and $v$
returns bottom. The theorem `nuum_mixed_counterexample` checks this failure.

For pure behaviors `nuum_elim` recovers a sufficient rule. Require $u$
to preserve binary joins, check both extremes and $K$, and compare on
$\mathrm{INR}\circ\mathrm{NUUM}$. Only $u$ needs the additivity hypothesis.
The more general `maaybe_elim` works for a closure $t$ above the raw
optional cast. It tests $t\,K$ and $t\circ\mathrm{INR}$, using finite
constructor joins below each fixed point and monotonicity of $v$.
Extending this argument to other signatures requires a corresponding
constructor approximation theorem.

For a concrete induction, consider the recursive value $Y\,d$ with
$d(x)=K\sqcup\mathrm{INR}\,x$. The raw cast $t=\mathrm{NUUM}$ fixes bottom
and $K$, preserves binary joins, and commutes with $\mathrm{INR}$ by
[Nuum.lean](../Hstar/Nuum.lean).
Thus $t\circ d=d\circ t$. Use $a=t$, $b=I$ and $f=g=d$ in the comparison
above to obtain $t(Y\,d)\sqsubseteq Y\,d$. Extensivity gives equality.
This proves membership for a recursive value containing both tags at
every depth. It requires only one-step constructor laws and the base case.
This example is a derivation on paper.

## Induction on finite Scott numerals

The numeral comparison uses one pure input guard $H$, defined by the cast and test in the [totality argument](#impredicative-certificates-for-total-functions).
Write $\nu_0=K$ and $\nu_{n+1}=\mathrm{INR}\,\nu_n$ for the finite
Scott numerals, where $\mathrm{INR}$ is Scott successor. For arbitrary programs
$a,b$ in the order completion,
[NatGuard.lean](../Hstar/Oracle/NatGuard.lean)
proves the exact comparison

$$
H(a)\sqsubseteq H(b)
\quad\Longleftrightarrow\quad
\forall n.\ a\,\nu_n\sqsubseteq b\,\nu_n .
$$

This uses the input guard from the numerical totality equations below.
To prove sufficiency, compare the guarded programs on each embedded pure
input. The guard either returns the same extreme on both sides or passes
one canonical numeral to both programs. Every application on a completed
input is covered by these comparisons on pure approximants. The proof
does not require a case split on arbitrary completed inputs.

A common step $s$ receives both the predecessor and the previous result.
Write $S\,s\,a=\lambda x.\,s\,x\,(a\,x)$. The rule is

$$
\frac{a K\sqsubseteq b K\quad H(a\circ\mathrm{INR})\sqsubseteq H(S\,s\,a)
\quad H(S\,s\,b)\sqsubseteq H(b\circ\mathrm{INR})}{H(a)\sqsubseteq H(b)}.
$$

The step at $\nu_n$ follows by transitivity through
$s\,\nu_n\,(a\,\nu_n)\sqsubseteq s\,\nu_n\,(b\,\nu_n)$.
The programs may use recursion and nondeterminism. Their outputs may
themselves be functions. The conclusion constrains neither termination
nor behavior outside the finite numerals.

For example, the same three hypotheses give
$H(u\circ a)\sqsubseteq H(u\circ b)$ for any observer $u$ by monotonicity.
Precomposition with an arbitrary function could send a numeral outside the domain. The rules
permit precomposition with successor, which preserves the domain.
A corresponding rule for structural codes would need the literal and
extreme cases together with a step using both hypotheses at each binary
constructor. The numeral proof alone gives no such rule.

### Comparing totality claims on codes

An evaluation graph also preserves the input of each observation. Here
`EnumCode` enumerates canonical structural codes, and `PAIR` packages a
code with its observed result.

Write $G(f)=\mathrm{EnumCode}\,(S\,\mathrm{PAIR}\,f)$ for the graph of $f$.
Each row of $G(f)$ lies below $G(g)$ exactly when its value lies below the
corresponding value of $g$. Take $K\,I$ to be the constant function with
value $I$, and $h$ a pure test returning $I$ when a program halts on its
input and diverging otherwise. Then

$$
G(K\,I)\sqsubseteq G(h)
\quad\Longleftrightarrow\quad
\forall b\ \mathrm{canonical},\ I\sqsubseteq h\,b .
$$

For natural number inputs one can decode a numeral from each tree, using
zero for other trees, provided every numeral has an encoding. The graph
retains the input on which the test succeeded. Simply joining all the
answers would express success on *some* input. Comparing numerical functions
also requires assurance that each answer denotes a finite numeral.

## Restricted recursion and well-founded induction

A single recursive program can mediate both directions of comparison.
[RestrictedRecursion.lean](../Hstar/Oracle/RestrictedRecursion.lean)
defines a table of recursive calls and a step by finite combinators.
For a call context $r$, step $s$, candidate program $f$, input $x$ and
possible predecessor $y$, write

$$
R_r(f,x)\,y = r\,y\,x\,(f\,y),\qquad
F_{r,s}(f)\,x = s\,x\,(R_r(f,x)),\qquad
W_{r,s}=Y\,F_{r,s}.
$$

Here $Y$ takes the least fixed point. The step can consult the table
as often as it wants. A context returning $I$ passes a recursive result
through. Either constant extreme hides it. More generally, call a context
$c$ sensitive when $c\,\mathrm{BOT}\ne c\,\mathrm{TOP}$. Monotonicity
forces every insensitive context to be constant. This gives a sufficient
dependency relation on pure inputs, even when $r,s,f$ are completed values.

$$
y\prec x \quad\Longleftrightarrow\quad
s\,x\text{ and }r\,y\,x\text{ are both sensitive}.
$$

Every pre-fixed point $F_{r,s}(b)\sqsubseteq b$ bounds $W_{r,s}$ from
above by ordinary fixed-point induction. Conversely, if
$a\sqsubseteq F_{r,s}(a)$, then $a\,x\sqsubseteq W_{r,s}\,x$ at each
accessible $x$, meaning there is no infinite descending chain from $x$.
Indeed, the induction hypotheses compare the tables at every sensitive
call when the step is sensitive. All other comparisons follow by
constancy. Agreement in order on pure arguments extends to the completion
by approximation. Thus global well-foundedness gives uniqueness. The
dependency relation can overestimate actual calls because a sensitive
step may ignore part of its table.

### A certificate for numerical recursion

[AccessibleRecursion.lean](../Hstar/Oracle/AccessibleRecursion.lean)
uses one pure program $e$ for both the table and the certificate.
On every pair of finite numerals $e$ must return the true selector $K$
for an edge from parent to child and the false selector $K\,I$ otherwise.
The mask $M_e$ checks both inputs with the numeral test, casts both,
and selects $I$ for an edge and divergence otherwise. A failed input
test makes the context constant in the recursive result.

Put $T=F_{M_e,H(s)}$ and $W=Y\,T$. Write $\mathrm{WF}(e)$ for the
Boolean specification together with well-foundedness of the relation.
Two rules share the same middle term.

$$
\frac{T(H(b))\sqsubseteq H(b)}{W\sqsubseteq H(b)}
\qquad
\frac{\mathrm{WF}(e)\quad H(a)\sqsubseteq T(H(a))}{H(a)\sqsubseteq W}.
$$

The first rule is valid for any completed $e$ by fixed-point induction.
For pure $e$, `guard_op` proves $F_{M_e,H(s)}(f)=H(F_{M_e,s}(f))$
even on malformed inputs. Thus both premises reduce to comparisons at
numerals. Guarding the candidate inside the table matters because a raw
input may cast to a numeral. The second rule needs well-foundedness.
For example, a self-loop and a step that just reads
its own entry can preserve arbitrary values at the loop.

For a single numeral, `le_fix_of_query` obtains accessibility from one
[comparison table query](../Hstar/Oracle/QLessTrees.lean)
under the Boolean specification. Other roots may have cycles. This
separates the two obligations hidden by `WF`. Adding a self-loop to an
empty semiboolean relation increases it pointwise, so a monotone test
cannot change from $I$ to divergence. The two Boolean selectors are
incomparable. This removes that obstruction but leaves the proof of
total Boolean behavior. The query is constructed from a pure presentation
in Lean. We still need rules connecting such a presentation to the
[quoted oracle](quoting-oracle.md) before using this certificate in
saturation. No proof width comparison with direct numeral induction
has been made.

## Impredicative certificates for total functions

System F, the polymorphic lambda calculus, gives a benchmark for the
strength of induction. Girard's representation theorem identifies the
numerical functions representable in System F with those provably total in
second-order Peano arithmetic. For each such function the six rules below
certify an implementation. This compares classes of functions up to choice
of implementation. It leaves open how to prove termination of a
*specified* implementation.

The proof has two parts. The [source calculus](../Hstar/SystemF/Certificate.lean)
has ordinary binders and a verified translation from System F. The
[untyped schemes](horn-schemes.md) implement binding by composition.
The local soundness arguments are formalized separately. A translation of every
source derivation into a finite set of terms on which saturation succeeds
remains open.

Totality on Scott numerals has a characterization by two closed equations. Let $C$
be the [Scott natural number cast](../Hstar/TestableNat.lean)
and $P$ its test for finite data. These are local mathematical names.
Here $C$ denotes `natType`. Put $T=P\circ C$ and $H(f)=S\,T\,(f\circ C)$.
[Totality.lean](../Hstar/SystemF/Totality.lean)
proves `numeric_iff` for an arbitrary pure program $f$.

$$
\boxed{
(\forall n\,\exists m,\ f\,\nu_n=\nu_m)
\quad\Longleftrightarrow\quad
H(C\circ f)=H(f)\ \land\ H(P\circ f)=T .
}
$$

On numeral inputs the first equation says the output is fixed by the cast.
The second says it passes the test. Divergence is fixed by the cast and fails
the test. On any other input the guard either suppresses both sides, raises
the same error on both sides, or supplies a canonical numeral to $f$.
This lets a proof about all numerals conclude ordinary combinator equalities.

The [certificate rules](../Hstar/SystemF/Certificate.lean)
keep the program separate from its proof. Write $\Gamma\vdash p:A$ when
$p$ reads an environment of type $\Gamma$ and returns an $A$. The newest
argument is the first field of a Church pair. Write $L,R$ for the first and
second projections and $U\,p\,e\,x=p\,(\mathrm{PAIR}\,x\,e)$ for the binder.
The first four rules manipulate terms.

$$
\frac{}{A,\Gamma\vdash L:A}
\qquad
\frac{\Gamma\vdash p:D}{A,\Gamma\vdash p\circ R:D}
\qquad
\frac{A,\Gamma\vdash p:D}{\Gamma\vdash U\,p:A\to D}
\qquad
\frac{\Gamma\vdash p:A\to D\quad\Gamma\vdash q:A}
     {\Gamma\vdash S\,p\,q:D}
$$

The remaining rules leave $p$ unchanged. In the first rule $\uparrow\Gamma$
shifts the free type indices to make room for a fresh variable $X$. In the
second, $D[A/X]$ substitutes $A$ without capturing variables. Allowing $A$
itself to contain quantifiers makes the rule impredicative.

$$
\frac{\uparrow\Gamma\vdash p:D}{\Gamma\vdash p:\forall X.\,D}
\qquad
\frac{\Gamma\vdash p:\forall X.\,D}{\Gamma\vdash p:D[A/X]}
$$

Soundness uses binary relations on behaviors. A function must carry related
arguments to related results, and a quantified term must do so for every
interpretation of its type variable. At the Church numeral type
$N=\forall X.\,(X\to X)\to X\to X$, run the iterator on two experiments
$(f,x)$ and $(g,y)$. The relation
$\{(f^n x,g^n y)\mid n\in\mathbb N\}$ contains the starting pair and is
closed under the simultaneous step. The two results therefore use a common
count. Fixing one experiment to Scott successor and zero makes that count
unique across all choices of the other experiment. This proves exact
numeral behavior, including exclusion of nondeterministic mixtures
(`natural_iff`).

[Representation.lean](../Hstar/SystemF/Representation.lean)
proves that erasure preserves term and type beta conversion and the numerical
function represented by the source program. A fixed adapter converts between
Scott data and Church iterators. Conversely `Derives.transfer` lets a
certificate of type $(N\to N)\to(N\to N)$ consume *any* implementation
satisfying the two equations and establish both for its output. For example,
a transformer can iterate its input function $n$ times from zero. The input
might come from an independent induction argument.

### Untyped certificates in the database

Write $\mathrm{Real}(a,p)$ for the judgment on the pair of $a$ and $p$. Two unary relations suffice. `Type a` says that $a$ is a type family,
a program that reads a stack of type arguments. `Real (PAIR a p)` says
that $p$ realizes the type read from $a$ at every valid stack. The
program itself is an ordinary combinator. It may have several certificates.

Write $L=\mathrm{CI}\,K$ and $R=\mathrm{CI}\,F$ for the projections, where
$\mathrm{CI}\,x\,f=f\,x$, $K$ selects the first argument and $F$ the
second. The free type variable at the top of the stack is $L$. An older
family $a$ becomes $a\circ R$ under a binder. Write $a\Rightarrow b$ for
`Arr a b`, $a\times b$ for `Prod a b`, and $\forall b$ for `All b`.

The three constructors have closed definitions. On a stack $e$, an arrow
pairs the Scott tag $1$ with the pair of $a\,e$ and $b\,e$. Products use
tag $2$. A universal pairs tag $3$ with the function taking the next type
argument $x$ to $b\,(\mathrm{PAIR}\,x\,e)$. Abstracting both parameters
gives a closed equation defining the arrow constructor. The conditional
rules for type formation and application still use variables.
For a substitution $f$, define

$$
\begin{aligned}
\mathrm{push}(a)\,e &= \mathrm{PAIR}\,(a\,e)\,e,\\
\mathrm{keep}(f)\,e &= \mathrm{PAIR}\,(L\,e)\,(f\,(R\,e)),\\
(\forall b)\circ f &= \forall(b\circ\mathrm{keep}(f)).
\end{aligned}
$$

Specialization substitutes $b\circ\mathrm{push}(a)$ for the quantified
type $\forall b$. The equations $L\circ\mathrm{push}(a)=a$ and
$R\circ\mathrm{push}(a)=I$ implement lookup, where $I$ is identity.
Under another quantifier, $\mathrm{keep}$ preserves the bound variable.
Generalization checks freshness by matching the *shape* of the context.

$$
\frac{\mathrm{Type}(a)\quad\mathrm{Type}(b)\quad
\mathrm{Real}((a\circ R)\Rightarrow b,p)}
{\mathrm{Real}(a\Rightarrow\forall b,p)}.
$$

In this rule $a$ describes the term environment. The premise makes it ignore the
newest type argument. Omitting the shift would allow the identity at
$X\Rightarrow X$ to acquire type $X\Rightarrow\forall Y.\,Y$.

The Lean module `Family` interprets type arguments as binary relations on pure behaviors. The order
completion can store a table for every such relation. Decoding a universal
type tests its body on one atomic table per relation. The key invariant,
`Rep`, requires a family to give the same meaning on **every** representation
of a stack. Thus a compound type, even a universal one, can replace the
atomic table for its meaning (`Rep.inst`). Only the soundness proof needs
these arbitrary tables.

To limit the application rule to three variables, store an argument as
$x=\mathrm{PAIR}\,a\,q$, so $x\,K=a$ and $x\,F=q$. Application then
uses just $x$, the result type $b$ and the function $p$.

$$
\frac{\mathrm{Real}(x)\quad\mathrm{Type}(x K)\quad\mathrm{Type}(b)\quad
\mathrm{Real}((x K)\Rightarrow b,p)}{\mathrm{Real}(b,p\,(x F))}.
$$

The other operations use certificates for closed combinators. Composition
$B$ implements weakening by composing with $R$. The binder
$U=(\mathrm{CB}\,(C\,\mathrm{PAIR}))\circ B$ uses the argument swap $C$ and $\mathrm{CB}=C\,B$.
The combinator $S$ shares the environment between a function and its argument.
Identity at $(\forall b)\Rightarrow(b\circ\mathrm{push}(a))$ specializes
a result under a context. This trades more intermediate terms for smaller
rules. For example, the first projection $L$ has type
$D=\forall X.\,(X\times X)\to X$. Specialize it at $D$ itself, obtaining
$(D\times D)\to D$. Partially applying composition gives $B\,L$ at
$(D\to D\times D)\to D\to D$. The crucial intermediate terms are
the specialized product and the projections of the argument certificate.

The numerical interface uses Church iterators directly. Write $E$ for
`Enum`, so $E\,g$ joins $g\,n$ over all Church numerals $n$, and
`Nat` for $N$. A certificate at $N\Rightarrow N$ implies

$$
E\,(\mathrm{CI}\circ p)\ \leq\ E,
\qquad E\,(\lambda n.\,p\,n\,I\,I\,(\mathrm{CI}\,n))=E .
$$

The first bounds the outputs. The second recovers the boxed *inputs*
after running the outputs as iterators, so an everywhere divergent program
fails it. These are consequences. The certificate itself gives the stronger
single-numeral guarantee and, via the adapter, the Scott characterization
above (`real_numeric`).

A useful next test would be the Ackermann function. Let $M=N\to N$,
let $s$ be Church successor and write $n[X]$ for the iterator $n$
specialized at type $X$. For Church numerals $m,n$ and a function $f$
of type $M$, put

$$
\mathrm{step}\,f\,n=n[N]\,f\,(f\,1),\qquad
A\,m=m[M]\,\mathrm{step}\,s .
$$

The inner iterator constructs a numeral and the outer one constructs a
function. The equations are $A\,0=s$, $A\,(m+1)\,0=A\,m\,1$ and
$A\,(m+1)\,(n+1)=A\,m\,(A\,(m+1)\,n)$. Since $\mathrm{step}$ takes $M$
to $M$, a single certificate at $N\to M$ would handle all levels. This
would test reuse of induction across types. Other induction rules may
also suffice.

When estimating width, include projections and partially applied
combinators in the cost of a certificate. A stronger benchmark would certify a universal evaluator for certified System F
programs with a default on invalid inputs. Diagonalization excludes a
System F implementation of that evaluator.

## Interpreting second-order arithmetic

The [arithmetic schemes](horn-schemes.md) extend combinatory logic with
the same stack and binder as the type families above.
Every theorem of classical second-order arithmetic $Z_2$ has a finite
derivation in the resulting Horn calculus under the translation below.
This is a mathematical argument about derivations. The Lean modules prove local
soundness lemmas and the general substitution lemma. The displayed
schemes are a mathematical transcription. The passage
from a textbook $Z_2$ proof to a Horn derivation is given here on paper.

This extension provides a benchmark for proof strength. Its semantic
model uses the full power set in the metatheory. The rules supply no
decision procedure for arbitrary sets and no inference from arithmetic
theoremhood to the observational order of the represented program.

The two new unary relations are `Form` for expressions and `Thm` for
theorems. Every expression has a number, a set of numbers and a truth
value. Each operation reads only the fields it needs. In particular the
existing binder `All` has two uses. For a body $b$ with a free variable
and an environment $\rho$, write $b(v,\rho)$ for evaluation at the stack
with $v$ pushed onto $\rho$. Let $\nu(n)=(n,\varnothing,\mathrm{false})$
and write $p(v)$ for the truth field of a value $v$. Then

$$
\mathrm{All}(b)(\rho)=
\bigl(0,\ \{n\mid p(b(\nu(n),\rho))\},\quad
           \forall v.\ p(b(v,\rho))\bigr).
$$

As a proposition this says the body always holds. As a set it collects
the numbers satisfying the body. The bound variable ranges over **all**
triples, including every subset of the natural numbers. This interpretation
is independent of the relational interpretation used by `Real`.

The Lean module `Arithmetic` represents arbitrary triples by atomic tables in the order completion.
Each of the six binary constructors is an ordinary tagged pair of
subexpressions evaluated on the same stack. The tags for implication,
equality, membership, successor, addition and multiplication are the Scott
numerals 4 through 9. Decoding is single-valued by `Reads.unique`.
Uniformity over all representations of the same environment justifies
instantiating a quantified variable with a compound expression.
`consistent` proves that `Zero`, which denotes $\nu(0)$ and doubles as
falsity, is invalid. No membership oracle is evaluated during deduction.

### Translation of formulas and proofs

Use implication `Imp` and falsity `Zero` as the classical propositional
basis. Write $x=y$ for the *formula* `Eq x y`, equality of triples.
The ambient equality still identifies combinators. Translate
number variables by the guard $D(x)\equiv x=x+0$, using `Add` for $+$.
Addition always returns a canonical number, so the guard selects precisely
the values $\nu(n)$. Translate successor by $s(x)=$ `Succ x x`, product by
`Mul` and membership by `Mem`. The latter reads the number of its first
argument and the set of its second. Translate quantifiers by

$$
(\forall n.\,\phi)^*=\forall v.\,(D(v)\to\phi^*),\qquad
(\forall X.\,\phi)^*=\forall v.\,\phi^* .
$$

Here $\forall$ on the right is `All`. Set variables occur only through
membership. Set equality abbreviates agreement at every guarded number.
All free number variables carry guard hypotheses. Closing a formula
discharges them by implication. Write $m<n$ as
$\exists k.\,m+s(k)=n$ with a guarded number witness $k$.

Substitution is the only operation on syntax needed in the proof.
The substitution proof in `Stack` works in any algebra satisfying the displayed equations, so its
carrier may be ground terms modulo derivable equality. Encode variable
$i$ by $L\circ R^i$ with $L,R$ the projections above. For a formula $b$
and argument $a$, `Laws.specialize` gives

$$
\operatorname{encode}(b[a/0])=
\operatorname{encode}(b)\circ\mathrm{push}(\operatorname{encode}(a)).
$$

The proof distributes composition through each binary constructor and
lifts it through the binder with $\mathrm{keep}$. `Laws.formation`
supplies the guards on these equations. The zero case uses the constant
function equation $(K\,x)\circ f=K\,x$. Each use of the lemma expands to
finitely many ground equalities, even under nested binders.

For the logical part use the Hilbert calculus. With $a,b,c$ arbitrary
formulas the rules supply $a\to b\to a$, distribution of implication
$(a\to b\to c)\to(a\to b)\to a\to c$, double negation elimination,
modus ponens and generalization. Universal distribution, vacuous
quantification by weakening, and specialization give the usual quantifier
rules with the freshness condition built into the shift. Reflexivity and
$x=y\to(b[x]\to b[y])$ give equality replacement in every formula.
Consequently each application of classical first-order logic translates
to a finite proof. Guarded number instantiation additionally requires
$D(t)$ for the term $t$, proved by term induction from the guards on
variables and the closure axioms for zero, successor, sum and product.

The basic arithmetic axioms now follow directly. The guard itself gives
$x+0=x$. Successor is injective on guarded inputs and disjoint from zero.
The three other recursion equations govern addition at successor and
multiplication at zero and successor. For order, $m+s(k)$ is a successor,
so $m<0$ is impossible. Cancelling successor gives
$m<s(n)\leftrightarrow\exists k.\,m+k=n$. Splitting $k$ into zero or a
successor yields $m<n\lor m=n$. The split follows by induction on the
property of being zero or a successor.

For any formula $b$ with parameters, choose the set witness
$W=\mathrm{All}(b)$. The two comprehension rules yield

$$
D(t)\ \to\ \bigl(t\in W\ \leftrightarrow\ b[t]\bigr).
$$

Generalize on a fresh $t$ and introduce the existential set quantifier
with witness $W$. This works even if $b$ quantifies over sets. Restricting
membership to numbers matters here. For an arbitrary triple $t$, its
number field alone need not determine $b[t]$.

Finally the induction axiom for any set expression $X$ is exactly

$$
0\in X\ \to\
(\forall n.\,D(n)\to n\in X\to s(n)\in X)\ \to\
\forall n.\,D(n)\to n\in X .
$$

Take $X=W$ and use the comprehension equivalence at zero, $n$ and $s(n)$
to obtain induction on $b$. This covers the axioms in Simpson's Definition
I.2.4. Induction on proof length completes the translation. Each line
requires finitely many terms, so the union of these terms and their
subterms suffices for abstract forward chaining with congruence.

Two example derivations need no additional arithmetic axioms. For
$b(n)=\forall X.\,(n\in X\to(X=X\to n\in X))$, implication introduction
and generalization give $b(0)$. Comprehension gives $0\in W$ for the
set defined by $b$. Substitution for $n$ passes under the binder for $X$.
For $W=\{n\mid n=n\}$, reflexivity and comprehension give $0\in W$
and $s(n)\in W$. Weaken the latter by $n\in W$ and $D(n)$, generalize,
and use set induction to obtain $\forall n.\,D(n)\to n\in W$.

The argument above gives no bound on database size or guarantee of proof
discovery in a fixed survey. It also leaves open how to reflect arithmetic
theorems into useful inequalities about untyped programs.

## References

- Stephen G. Simpson (2009)
  [Subsystems of Second Order Arithmetic, second edition, Definition I.2.4](https://api.pageplace.de/preview/DT0400.9780511577277_A23679001/preview-9780511577277_A23679001.pdf#page=23)
  Classical logic, arithmetic axioms, induction and full comprehension.
- Jean-Yves Girard, Yves Lafont, Paul Taylor (1989)
  ["Proofs and Types", Chapter 15](https://people.mpi-sws.org/~dreyer/tor/papers/girard.pdf#page=129)
  Representation of numerical functions and the diagonal obstruction to self-evaluation.
- Dana S. Scott (1976)
  "Data Types as Lattices"
  SIAM Journal on Computing 5(3)
  Types as closures over reflexive complete lattices, with TOP as error.

## Open questions

Can the [semantic induction rule](semantic-induction.md) supply the accessible
domain used in restricted recursion? For a transition $f$ let $A_f$ be
the least bound $z$ such that $f\,x\sqsubseteq z$ implies $x\sqsubseteq z$
for all $x$. The theorem `inductiveSup_test_iff` in
[Induction](../Hstar/Oracle/Induction.lean) characterizes
$x\sqsubseteq A_f$ by testing $h\,x=\mathrm{BOT}$ for every strict
binary-join-preserving $h$ satisfying $h\sqsubseteq h\circ f$.
A useful test case is a countdown that loops at zero, returns $I$ at one
and calls its predecessor otherwise. Its positive inputs are accessible.

Other open problems are to translate source derivations to finite sets
of terms sufficient for saturation, compare widths on a common numerical
inequality and reflect arithmetic certificates into program inequalities.
