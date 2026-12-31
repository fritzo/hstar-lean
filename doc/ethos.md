# Programs as a foundation for mathematical discovery

We want a small theory of programs in which ordinary mathematics is
expressible and many useful theorems are easy to discover. People choose
axioms, grow a body of deductions, notice regularities and gaps, seek
proofs and counterexamples, and revise the theory. A productive law can
change which conjectures we even think to ask.

## What we want to discover

Start with an observation of a program. Write `EQUAL` for equality of
observable behavior, `LESS` for inclusion of successful observations
and `NLESS` for evidence that inclusion fails. When both signs are
missing, the comparison is open. Seek mathematical structures that
explain these observations and return new facts about ordinary programs.

A translation is especially useful when the translated objects can be
applied, composed, compared and substituted into unrelated experiments.
For instance, [changing one argument of a fold](fold-arguments.md)
explains list map, length and tree mirror. Ordinary composition proves
that mapping preserves length, even on inputs outside the intended
datatype. This extra generality gives the result more uses in search.
Keep codes when they help, and ask which operations and proofs can
survive erasing the codes.

## Stay within Scott continuity

Prefer finite programs in the untyped lambda calculus with nondeterministic
join. The combinators `S`, `K` and `J` implement substitution, constants
and join. We call the calculus SKJ and its contextual observational
equality `H*`. The definable program `A` collects admissible retraction
pairs. The [completion](completed-observations.md) contains additional
behaviors that may lack finite definitions.

Scott-continuous operations are monotone and preserve directed suprema.
A directed family is nonempty and any two members have a common upper
bound in the family. Each finite observation of the result at its
supremum already holds at some member. This gives an experimental
meaning to continuity. It gives no algorithm for finding that member.

Use the following preferences when choosing a representation.

1. Try finite SKJ programs and the three existing judgments first.
   A type can restrict observations, a collection can act on tests,
   and a datatype can supply a recursion principle.
2. For a proposed continuous operation, seek a realizing program.
   If only a completed element is available, consider naming it by a
   constant. State which observations characterize it, what assumptions
   they cost and which inferences actually expose them. A continuous
   [comparison oracle on codes](quoting-oracle.md) can be noncomputable.
3. Treat discontinuous operations and additional noncomputable relations
   as exceptional. Seek a lower bound for the required capability.
   Try changing the representation, carrying evidence as an argument,
   or [proving existence without computing a selector](internal-collection.md).
   An obstruction on [one representation](singleton-arguments.md)
   leaves the others open. Record the scope and the expected gain
   before proposing an exception.

Keep logical assertions distinct from executable tests. A proof that
every input has a witness can leave the choice nonuniform. A name for
an oracle supplies no automatic procedure for inferring its answers.
See [native interpretation and proof cost](native-interpretation.md).

## Strength and self-hosting

Maintain a checked reference theory while exploring alternatives.
When one representation supersedes another, replace it in place.
Migrate its callers and negative tests, delete obsolete code and update
the status documents. Git history preserves discarded experiments.
Our first benchmark is full second-order arithmetic, written `Z_2`.
The [annihilator theory](working-theory.md) translates proofs from
the [formalized source calculus](source-arithmetic.md). Keep separate
the check against a standard presentation, the translation, soundness
in the intended model and the implementation of each law.

[Stronger set theories](program-foundations.md) test foundational
strength. [Dependent types](dependent-research.md) test whether we
can translate Lean reasoning directly. For self-hosting, take an
actual proposed shortcut and show how to eliminate its uses in the
underlying Horn theory, including signed inferences and future
extensions. [Fixed-point replay](fixed-replay.md) gives an example.
[Exported application equations](self-checking-rules.md#exporting-actual-lean-equations)
connect actual Lean statements to independently checked certificates.
A semantic proof in Lean alone leaves this task open.

## How to measure progress

Grow a finite body of deductions one program at a time. An equivalence
graph (E-graph) stores classes of programs known to be equal. A node
records a way to build one class from others. Choose the next class by
the total probability of its descriptions under a learned grammar.
At fixed classes saturate **all** available nodes, equations, order
facts and Horn rules. A Horn rule infers one conclusion from a
conjunction of facts. Merging equal classes enables further inferences.

Subject to strength and the preferences above, seek many discoveries
at a fixed class budget. Measure useful conclusions on common programs,
the first budget at which each appears, and the intermediate classes
needed for a replay. Record nodes, merges, time and memory. Compare
fixed weights first, then refit and test on independent families.
[Proof width](narrow-proofs.md) and syntax counts guide experiments.
Full saturation measures the effect of sharing and discovery.

Avoid storing functions as binary relations. Use application for
programs and count the cost of every extra primitive. For a genuine
many-to-many relation, measure density and inference cost. Packing
arguments into a pair also costs a class when the pair is new.

Keep assumptions auditable. Name the model class in any separation,
and record which alternatives it excludes. An unsuccessful search
leaves the question open. See [the proof workflow](../AGENTS.md).
