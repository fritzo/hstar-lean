# Mathematics as an experimental science

We judge a foundation partly by the mathematics it helps us discover.
If we give two equally strong theories the same resources
and ask each to prove everything it can, what will we learn from each?
Which will suggest better questions, more general concepts, or simpler
axioms for the next round?

Our starting point is a universe of computer programs. In the untyped
calculus SKJ, `S` distributes an argument to two programs, `K` forms a
constant function, and `J` takes a nondeterministic join. We identify
programs by what can be observed about them in every context, the
observational equivalence called H*. The
[completion](completed-observations.md) lets us study behaviors beyond
those we know how to express by finite programs.

## What we observe

We grow a body of deductions without choosing a theorem in advance.
Our instrument combines an equivalence graph (E-graph) with forward
inference. Each E-class groups expressions currently proved equal.
An application E-node records that applying a program from one class
to a program from another gives a result in a third.

We fit a probabilistic context-free grammar to a corpus of examples.
Each expression gets its weight by multiplying production probabilities.
Alternative descriptions of the same object contribute to its total mass.
We admit the next simplest class by this measure, then saturate.
Horn rules, each drawing one conclusion from a conjunction
of premises, add every derivable node and fact among the available
classes. Equations merge classes. A merger can expose further deductions
and change which object we encounter next.

The distinction between classes and nodes matters. Even with the
population of objects held fixed, we can discover many new ways to
build them from one another. Freezing the initial application nodes
would hide these discoveries.

## How the theory changes

Gaps in our deductions guide the next experiment. For example, we ask
whether every observation of one program is also an observation of
another. We distinguish a proved comparison, a proved failure of
comparison, and an open question.
We can automate the search for statistical patterns in these gaps.
The creative work includes deciding which patterns deserve an
explanation and inventing the concepts to express it. A particularly
interesting conjecture explains many gaps with one rule and predicts
consequences outside the examples that suggested it.

We bring such conjectures to Lean to seek proofs, counterexamples and
weaker hypotheses. A counterexample can reveal a missing distinction
between kinds of programs. Even a law we can already derive may be
worth adding as a rule. It can make a proof accessible when the
intermediate programs of the original argument fall outside the search
budget.

Record whether a rule follows from the current axioms, holds in the
intended model by a separate argument, or remains conjectural.
Agreement on a sample leaves the general claim open.

This process leaves the foundations open to revision. We can propose
stronger axioms or give a name to a behavior in the completion, recording
separately whether a finite program realizes it. Each sufficiently strong,
consistent, effectively axiomatized theory still faces incompleteness.
We can choose to study a succession of such theories, and we can make
mistakes along the way.

## What makes a good foundation?

We seek both mathematical strength and a productive language for search.
Our first strength milestone is [full second-order arithmetic](finite-sequents.md).
We establish a lower bound by translating proofs and checking what the
translated statements mean. Stronger set theories are longer-term goals.
Translating theorems from Lean could enrich the corpus and connect us to
existing mathematics. The central aim remains discovering new mathematics.

We especially value concepts that connect several subjects through
ordinary program equations and inequalities. For example, write `BOT`
for the least behavior, `DIV` for the test sending every other behavior
to the greatest one and fixing `BOT`, and `≤` for observational order.
For programs `f` and `g`, [a logical implication](kernel-order.md)
becomes a single comparison in the completion.

```text
For every input x, f x = BOT implies g x = BOT
                    if and only if
                  g ≤ DIV ∘ f
```

Here `∘` is composition and juxtaposition denotes application.
A discovery about predicates can immediately
participate in deductions about programs. This is one reason to look
for an algebraic account of induction, recursion and types.

## How to compare proposals

Measure what becomes discoverable at a given cost. Track resolved
comparisons on a common set of expressions, including examples withheld
from training. Also examine what each theory discovers in the population
it selects for itself. Record class mergers, application nodes, time and
memory. Vary the training corpus to see which effects persist.

Keep the large saturation experiments in the inference engine and the
mathematical investigations here. Pass small, informative examples and
conjectures in one direction, checked laws and counterexamples in the
other. When reviewing an experiment, save room for the question no
benchmark anticipated. **What did we learn that changes the theory we
want to try next?**
