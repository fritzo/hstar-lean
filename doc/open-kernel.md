# Full second-order arithmetic by specialization and discharge

Two forward rules and a finite library of closed combinators suffice to
interpret the full second-order arithmetic calculus in this repository.
The target uses one unary predicate. It has a model on the original
observation completion. All starting schemas and all ground terms have
pure finite representations in combinatory logic with join.

The main results are `Power.compact_translation` and `Power.compact_sound`.
They translate each finite proof of a sentence in `Power.Deriv .full` and
give ordinary truth for every sentence proved by the translation's target.
The source has unrestricted comprehension, including formulas with bound
set variables, and induction for set membership. This is a lower bound
by proof interpretation. No completeness for arithmetic truth or upper
bound on proof strength follows.

## Two rules

The rules specialize a schema at an argument and consume a proved premise.
Write `K x` for the constant function returning `x`, and `H` for the unary
predicate. A packet is a finite list of atomic premises ending in an atomic
conclusion. The constructor `done a` ends a packet. The constructor
`need a r` prepends the premise `a` to the packet `r`.

```text
H f                         H (K (done a))    H (K (need a r))
-------------               -----------------------------------
H (K (f x))                 H (K r)
```

The ground facts are `H (seed l)` for the labels `l` in `OpenBook`.
The 43 constructors of `Ground.Label` expand to 61 choices. Literal
formation contributes eight extra choices, seven fields with a single bit
each contribute one, and the two-bit lookup step contributes three.
All logical content resides in this library and the equational background.
Counting the two rules alone would hide that cost.

For example, transitivity takes a context and three expressions. The
argument is a pair of the context and a nested pair of the expressions.
Specializing produces a packet requiring the context and expression
formation facts, then the two input sequents, then yielding the composite
sequent. Each discharge leaves a reusable suffix. In particular no
procedure inspects the desired conclusion to choose a substitution.

The separation of premises from packets is essential. The first field
of `need` is always read as an atomic judgment. A proof of a conditional
packet cannot serve as a proof of that atom. Distinct tags and injective
pairing give unique decoding (`Library.packet_injective`). Even on
arbitrary completed values, the model only accepts functions that return
valid finite packets at every argument. The two rules preserve this
property (`Library.universal_closed`).

## Open expressions

Substitution is ordinary composition on environments. The encoding uses
a pair as a stack cell. Write `first` and `rest` for the projections,
`id` for identity, `∘` for composition and `push a b` for the map taking
an environment `e` to the pair of `a e` and `b e`. The first variable is
`first`. Weakening an expression `p` gives `p ∘ rest`, and substituting
`a` for its first variable gives `p ∘ push a id`.

Application stores a tagged pair of open expressions evaluated in the
same environment. A binder stores a tagged function of the new argument.
For a substitution `s` the critical equation is

```text
wrap p ∘ s = wrap (p ∘ push first (s ∘ rest)).
```

The first projection preserves the freshly bound variable while the
tail feeds the old environment to the substitution. The corresponding
lemmas are `Frame.substitution`, `Frame.enc_inst` and `Frame.enc_ins`.
The model separates distinct syntax by supplying a stream of distinct
variable tags and probing each binder with a fresh tag
(`OpenModel.enc_injective`). The infinite stream is a separation witness
in the proof. The inference rules never generate it.

The original zero-fiber binder takes the supremum of the inputs on
which a family vanishes. The construction retains that binder as syntax
and compiles its introduction and elimination laws. It does not compute
a discontinuous operation on arbitrary semantic arguments. The
impredicative interpretation is used in the ambient soundness proof.
The ground proof system has no call to that interpretation. In particular,
this argument does not settle whether the full semantic binder can be
recovered from the enumeration of vanishing pairs.

## What is checked

The ground proof uses only finite congruence derivations. `OpenKernel`
gives nine equations, comprising two projections, associativity and
right identity for composition, two projections through a pointwise
pair, and composition through literal, application and binder formation.
`OpenModel.frame` proves all nine without well-formedness hypotheses.
Associativity and composition through application use three operands.
The Horn presentation packs larger tuples into pairs. Its two-variable
count refers to predicate rules.

`OpenRules` describes the unary relation by clauses with formation guards.
`OpenTranslate` gives the interpretation uniformly for every algebra
satisfying the equations. `OpenSound` constructs a model using the existing
cut calculus and checks the guards, including the variable lookup rules.
This is a semantic expansion leaving the old carrier, application and
order unchanged. It is not a claim of syntactic conservativity over any
particular incomplete proof calculus.

`OpenGround` takes the quotient of finite trees by the congruence generated
by the nine equations. `OpenBook` gives each label's input list and output
as an explicit function of two parameters. `OpenProof` gives ordinary finite
proof trees over this quotient. `OpenSchemas` compiles a clause to a
packet. `OpenLift` builds the seed combinators by lifting every operation
pointwise to a common parameter. `OpenCompact` proves that the smaller
calculus derives exactly the same atomic judgments (`Ground.compact_iff`).
It also proves that specialization is realized by application
(`Ground.eval_specialize`) and that a compact proof replays under the
two rules (`Ground.Compact.replay`). `OpenPure` proves pure term existence
for each seed and ground expression.

Specialization in the ground proof uses the reduced packet. The theorem
about its denotation does not bound the number or size of intermediate
terms required by a concrete engine reducing a seed. Neither an efficient
enumeration nor automatic discovery in any particular finite universe has
been proved.

## Review

Run the following commands from the repository root.

```sh
lake build Hstar.Oracle.OpenCompact Hstar.Oracle.OpenPure
lake env leanchecker Hstar.Oracle.Open{Kernel,Model,Rules,Translate,Sound,Ground,Book,Proof,Schemas,Lift,Compact,Pure}
lake test
```
