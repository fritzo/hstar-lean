# In search of native proof-theoretic strength

This document outlines a multi-day research program to systematically discover
compact, native Horn principles over the untyped lambda-join-calculus (`SKJ`)
and its completed observation order (`Hstar.Observation.Completion`) that confer
high proof-theoretic strength without hand-porting textbook foundations.

## Motivation

Previous work in this repository achieved strong proof-theoretic lower bounds
by porting existing external foundations into `Completion`: full second-order
arithmetic ([reflection-roadmap.md](reflection-roadmap.md)), higher-order logic
([hol-projection.md](hol-projection.md)), Zermelo-Fraenkel set theory with
nested universes ([program-foundations.md](program-foundations.md)), and
relational `PA`/`ID_1` ([proof-discovery-and-strength.md](proof-discovery-and-strength.md)).
In parallel, several native combinatory discoveries achieved an unusually high
ratio of mathematical consequences to descriptive complexity:

- The pair binder `A = ⨆ { ⟨r, s⟩ | r ∘ s ≤ I }` ([main.tex](../papers/acombinator/main.tex),
  [a-characterizations.md](a-characterizations.md)) yields polynomial and prenex
  polymorphic types from three universal Horn clauses, with a short recursive
  implementation and an exact fresh-name operational semantics.
- The finite bound-pair binder `D = A (λr s. ⟨r, s BOT⟩)`
  ([bounds-and-closures.md](bounds-and-closures.md)) binds every completed
  element simultaneously with its antitone annihilator `N x`.
- The finite observer universe `U` ([observer-universe.md](observer-universe.md))
  captures all [observer type codes](observer-types.md) as fixed points of one
  Scott closure.
- The polymorphic Church test `N c I BOT = BOT <=> c ≤ V`
  ([church-order.md](church-order.md)) turns universal quantification over all
  invariants (`∀f x, f x ≤ x => c f x ≤ x`) into a single experiment.
- The Boolean center ([boolean-center.md](boolean-center.md)) realizes the full
  powerset of `Nat` via two equations `p ⊔ q = U` and `p ∘ q = E`.
- Literal-plus-structural quotation ([semiset-codes.md](semiset-codes.md),
  [quoting-oracle.md](quoting-oracle.md)) exploits Bohm's theorem so closed pure
  normal forms act as literal leaves rather than syntax trees.

Ported foundations often split into two mismatched halves: cheap local bridges
that act on literal combinators and do most of the finite-budget work, paired
with a large closed strength assertion encoded through deep de Bruijn
environments. The hypothesis of this research program is that **induction and
proof-theoretic strength may themselves have native, information-theoretic or
observer-algebraic characterizations hiding inside `SKJ` and `Completion`**, on
the model of `A` and `U`.

## Guiding hypothesis: information and observers

We may have been looking for induction one level too high: perhaps the
primitive notion is **information under program transformation**, and ordinary
propositions, types, quotation, and induction emerge as universal properties of
observers.

In `SKJ`, programs are simultaneously objects of observation and instruments of
observation. Existing results already hint at a common algebraic habitat:

- `Y`, `V`, `P`, `A`, `U`, callback streams ([generated-data.md](generated-data.md)),
  unique fixed points ([unique-fixed-points.md](unique-fixed-points.md)), and
  residual hyperdoctrines ([residual-hyperdoctrine.md](residual-hyperdoctrine.md))
  all express forms of inductive generation directly inside the order algebra.
- Symmetry and invariance results ([two-probes.md](two-probes.md)) show that
  commuting with just two fixed relabelings forces an arbitrary operation on
  families to be projection at a coordinate.
- Correlated pair binders (`A`, `D`) show that order-reversing logical
  operations (such as retractions or annihilators) become ordinary monotone
  objects when we bind the graph of compatible positive and negative
  information.

Rather than starting from a textbook proof system and shrinking its encoding,
we will search directly for small universal objects, relations, and Horn
principles in `Completion` whose independent characterizations coincide and
that cross the infinitary boundary separating continuous recursion from strong
induction.

## Constraints and semantic boundaries

Every candidate discovery must respect hard semantic and verification
boundaries while targeting a clear set of engine-compatibility constraints.

### Hard semantic constraints

1. **Fixed ambient model (`Hstar.Observation.Completion`).** Every term,
   constant, and predicate must have an explicit denotation inside
   `Hstar.Observation.Completion` ([completed-observations.md](completed-observations.md)).
   No transfinite semantic extensions outside `Completion`, no Scott-discontinuous
   combinator applications, and no unverified opaque symbols.
2. **Full-completion quantification.** Every schematic Horn rule must be proved
   sound for arbitrary completed assignments (`∀ x y : Completion, ...`), not
   merely for pure finite `SKJ` terms. When a rule genuinely restricts to a
   definable or guarded subset (such as canonical codes or pure normal forms),
   that guard must appear explicitly as a premise.
3. **Standard Lean axioms only.** All soundness and transfer proofs in Lean 4
   must compile with zero `sorry`, zero added calculus axioms, and `#print axioms`
   restricted to `[propext, Classical.choice, Quot.sound]`.
4. **Honest scope separation.** Distinguish clearly between:
   - *Definability* (existence of a finite pure `SKJ` term) vs. *completed
     existence* (an element of `Completion` built by infinite joins),
   - *Semantic validity* in `Completion` vs. *syntactic proof transfer* from a
     reference theory vs. *finite-budget discovery* under forward-chaining
     saturation,
   - *Conservativity* over the equational base vs. *native program laws*
     ([conservative-learning.md](conservative-learning.md),
     [native-validity.md](native-validity.md)).
5. **Pure `SKJ` preferred, completed constants disciplined.** Prefer pure `SKJ`
   definable combinators (optionally using structural codes when genuinely
   needed). A noncomputable completed constant (such as `OLESS` or a reflection
   oracle) or an auxiliary relation (such as `UniqueFix` or recoverability) is
   permitted only when we also establish why no pure combinator suffices and
   pin down a crisp algebraic/Horn characterization.

### Forward-chaining Horn engine constraints

To remain usable by equivalence-graph plus Datalog forward-chaining saturation:

1. **Fixed binary function signature.** Build over the existing binary
   combinatory operations (`APP`, `COMP`, `TRAN`, `SUBS`, `JOIN`) without
   introducing new dense binary functions.
2. **Low-arity conditional rules.** Conditional Horn rules and negative (`NLESS`)
   rules should use at most two free variables (at most three only for rare,
   explicitly justified sparse exceptions). Unconditional `EQUAL` and `LESS`
   identities of higher arity may be lowered by combinatory abstraction.
3. **Sparse auxiliary relations and low-cost nullaries.** Nullary constants and
   unary relations are inexpensive provided new nullaries ship with tight
   arity-boundary and separation laws. Binary relations must remain sparse and
   non-extensional where appropriate.
4. **Literal leverage.** Conclusions should export cleanly to ordinary `EQUAL`,
   `LESS`, and `NLESS` judgments so congruence closure, monotonicity, and
   existing closure/order laws amplify them immediately.

## Soft aesthetic and discovery objectives

Good foundational discoveries in `SKJ` share recognizable traits that we treat
as soft search objectives rather than rigid requirements:

- **Disproportionate power-to-size ratio.** A few short Horn clauses or a short
  recursive combinator should yield consequences far beyond the motivating
  example.
- **Coincidence of independent characterizations.** As with `A` (order-theoretic
  supremum = unique solution of three Horn clauses = short recursive term =
  fresh-name machine), treat the coincidence of independent views as the
  strongest signal that an object is mathematically intrinsic.
- **Zero-wrapper literal coding.** Follow the pattern of `A` (closures are
  programs), `COMP INR f` (zero tests are single-tag combinators), and literal
  normal-form quoting (pure normal forms need no syntax tree). Avoid deep
  de Bruijn environment spines whenever curried combinators, closures, or
  observers suffice.
- **Cheap or erased proofs.** Either erase proofs completely into Horn rule
  firings, or represent proofs as tiny executable combinator transformations
  (for example `h` in `q = h ∘ p`) that compose by ordinary `COMP` and `S`.
- **Narrow proofs.** Minimize proof width `w_{D,T}(q)` — the number of extra
  equivalence classes beyond the statement's own subterms needed to complete a
  derivation ([narrow-proofs.md](narrow-proofs.md),
  [proof-discovery-and-strength.md](proof-discovery-and-strength.md)).
- **Open-mindedness on logical shape.** Allow that the fundamental judgment
  may have two, three, or four arguments, may look like information refinement,
  determination, or game minimax rather than truth, and may yield ordinary
  propositions only as a derived special case.

## Evaluation criteria and diagnostic instruments

We initially avoid scoring candidates solely by how many textbook axioms they
reproduce, which biases search back toward familiar encodings. Instead we
evaluate every candidate across five complementary lenses: intrinsic universal
properties, a three-level strength criterion, explicit background-theory
accounting, model-theoretic ceilings, and finite-budget proof economy.

### 1. Three-level strength criterion and initial targets

Distinguish three levels of proof-theoretic success:

| Level | What it establishes |
| --- | --- |
| Semantic expressiveness | A judgment characterizes well-foundedness or another difficult property in `Completion`. |
| Individual proof strength | The calculus proves termination or well-foundedness of a particular challenging construction. |
| Uniform proof-theoretic lower bound | The calculus faithfully interprets a specified strong proof system, or proves a corresponding family of transfinite induction principles. |

The third level is our primary mathematical success criterion. Two concrete
initial reference targets set the bar high enough to force genuinely infinitary
induction while leaving wide freedom in the choice of logic:

- **`ATR_0` / Feferman-Schutte ordinal `Gamma_0`:** either a faithful
  interpretation of arithmetical transfinite recursion, or a direct native
  construction of transfinite induction along a transparent family of ordinal
  notations cofinal in `Gamma_0`.
- **`ID_1` / Bachmann-Howard ordinal:** non-iterated positive inductive
  definitions, where the existing `interpretID1` interface in
  [PositiveInductive.lean](../Hstar/Oracle/PositiveInductive.lean) provides a
  convenient comparison point.

Classical logic is not required up front: a native constructive, substructural,
or unfamiliar logic reaching `Gamma_0` or Bachmann-Howard strength is equally
successful, with classical interpretations treated as a possible later layer.

### 2. Permitted background theory and strength accounting

Whenever we claim a strength bound for a newly discovered rule set, record
explicitly which background standard it inherits:

| Standard | Permitted background |
| --- | --- |
| **Minimal** | Combinatory computation, join, order, congruence, and extensionality |
| **Native** | Additionally, established program laws for `A`, `V`, `Y`, types, observers, and related constructions |
| **Logical** | Additionally, an existing calculus of sequents, substitution, quantification, and classical reasoning |

Our target standard is **Native**, using **Logical** as an intermediate
research instrument and stripping inherited logical machinery down to **Native**
(or **Minimal**) once a candidate succeeds. Every inherited principle that
contributes proof-theoretic strength must be accounted for separately so that
background strength is never misattributed to a small added rule.

### 3. Intrinsic universal-property checklist

For every proposed combinator, relation, or rule schema, test:

| Property | Diagnostic question |
| --- | --- |
| Intro / elim | Does it have simple, symmetrical introduction and elimination rules? |
| Substitution | Is it preserved under precomposition / substitution? |
| Composition | Do small witnesses compose into larger witnesses without wrapper growth? |
| Extremality | Does it have a least or greatest characterization supporting induction or coinduction? |
| Reflection | Can it express or apply to its own instances? |
| Equational export | Does it specialize directly to ordinary `EQUAL` / `LESS` / `NLESS` facts? |
| Generation vs. fixed points | Does it separate inductively generated objects from arbitrary fixed points? |
| Coincidence | Do independent order-theoretic, algebraic, and operational views coincide? |

### 4. Model-theoretic strength ceilings and diagnostic litmus ladder

To detect quickly whether a candidate Horn system is capped below a target
ordinal, test whether its rules remain sound in restricted submodels of
`Completion`:

- **Finite / algebraic approximations:** separates non-trivial inductive
  principles from pure equational/lattice laws.
- **Pure / computable behaviors (`D`):** rules satisfied with arithmetical
  interpretations of auxiliary predicates inside computable behaviors cannot
  force non-computable witnesses on their own.
- **Arithmetical and hyperarithmetical (`Delta^1_1`) submodels of `Completion`:**
  detects whether a system is capped below `Pi^1_1-CA_0` or `Z_2`, analogous to
  the countermodel separations in [separation-deletion.md](separation-deletion.md).

In parallel, maintain a small **diagnostic litmus ladder** of pure `SKJ` target
statements spanning increasing proof-theoretic tiers (treating individual
examples as diagnostics rather than substitutes for a uniform lower bound):

- **Tier 0 (Elementary / equational):** recursive list/arithmetic identities,
  `Y (DIV ∘ f) = DIV (Y f)`, irrationality of `sqrt(2)` as a zero-test.
- **Tier 1 (`PA` / `epsilon_0`):** operational Ackermann totality (provable in
  `PA`, [proof-discovery-and-strength.md](proof-discovery-and-strength.md)),
  and — strictly beyond `PA` — general Goodstein/Hydra termination equations
  and `UniqueFix` for `epsilon_0` orderings.
- **Tier 2 (`WKL_0` / `ACA_0` / `ATR_0`):** Cantor-space compactness / Konig's
  lemma on binary `SKJ` trees, arithmetical comprehension zero-sets,
  comparability of computable well-orders, and transfinite induction toward
  `Gamma_0`.
- **Tier 3 (`ID_1` / `Pi^1_1-CA_0`):** well-foundedness of countably branching
  trees, disjunctive/existential positive inductive definitions (overcoming the
  `D ∧ Box_R` obstruction in [PositiveInductive.lean](../Hstar/Oracle/PositiveInductive.lean)),
  `UniqueFix` on universal recursive graphs.
- **Tier 4 (`Z_2` / `ZFC` / Universes):** uniform reflection of a lower-tier
  Horn saturator (`Y F_T ≤ G`), Borel determinacy instances, and higher-order
  totality / universe principles.

### 5. Finite-budget proof economy

Whenever a candidate survives semantic soundness and strength checks, measure
proof economy separately from asymptotic strength:

- Rule count, free-variable count, and extra nullary/relation count;
- Proof steps, predicate/subterm width, and extra classes `W_{D0}` on the
  litmus ladder (using verified saturators as in
  [DomainDiscovery.lean](../Hstar/Oracle/DomainDiscovery.lean));
- Whether saturation actually discovers target equations from unseeded bases
  at fixed class budgets.

## Research paths to explore

The difficult boundary across all paths is **infinitary premises**: continuous
recursion excels at finite evidence, whereas major jumps in proof-theoretic
strength require certifying rules whose premises quantify over an infinite
collection (such as all children of an infinitely branching tree, all
invariants, or all strategies). The seven paths below attack this boundary from
distinct algebraic angles.

---

### Path 1: Recoverability, determination, and the self-quoting calculus observer

**Summary:** Test whether information refinement (`p ⊢ q` iff `∃h, q = h ∘ p`)
and its non-factorizable semantic counterpart (`p ⊨ q` iff `∀f g, p f ≤ p g => q f ≤ q g`)
yield a unified, wrapper-free foundation for induction, quotation, and
extensionality.

**Core constructions to formalize:**

1. **Recoverability algebra (`p ⊢ q`):**
   - Reflexivity (`I`), cut (`COMP`), conjunction (pointwise pairing),
     projections, substitution (precomposition), application (`S`), and
     weakening (`K`) are literal combinator operations.
   - On Scott closures, `c ⊢ d <=> d ∘ c = d <=> c ≤ d`, and type intersection
     `P c d = V (c ⊔ d)` is the strongest common consequence (disjunction of
     information), connecting to [ObserverOrbit.lean](../Hstar/Oracle/ObserverOrbit.lean).
   - Membership emerges from point evaluation `E_x = λf. f x` via
     `x ∈ R <=> R ⊢ E_x`; for `R_c f = f ∘ c`, `x ∈ R_c <=> c x = x`.
   - **Canonical greatest witness:** Because composition distributes over
     arbitrary joins on the left, `q /_∘ p = ⨆ { h ∈ Completion | h ∘ p ≤ q }`
     always satisfies `(q /_∘ p) ∘ p ≤ q`, giving the witness-free equivalence
     `p ⊢ q <=> (q /_∘ p) ∘ p = q`.
2. **Trace observer induction (`R ⊢ T`):**
   - For any seed `z` and step `s`, let `T f = ⟨f z, T (f ∘ s)⟩` by least fixed
     point, and `H f = f ∘ s`.
   - Then `T ⊢ E_z`, `T ⊢ T ∘ H`, and whenever `R ⊢ E_z` (via `a`) and
     `R ⊢ R ∘ H` (via `b`), the least fixed point `h w = ⟨a w, h (b w)⟩`
     satisfies **`h ∘ R = T` exactly** (no strictness or uniqueness premise:
     `h_0 ∘ R = BOT ≤ T`, induction on unfoldings gives `h ∘ R ≤ T` by left
     continuity of composition, and `h ∘ R` is a fixed point of `T`'s step).
3. **Self-quoting calculus observer (`T_SKJ`):**
   - Using the single generator `G x = x I K K J S` from
     [SinglePoint.lean](../Hstar/Oracle/SinglePoint.lean) (`G G = S`,
     `G S = K`, `G K = J`), define by least fixed point:
     ```text
     T f = ⟨ f G,  λk. T (λx. k (T (λy. f (x y)))) ⟩
     ```
   - With `literal = fst` and `apply a b w = a (snd w b)`, every finite pure
     `SKJ` term `t` gets an executable quotation `q_t` satisfying
     `q_t (T f) = f t` for all `f ∈ Completion`, `eval a = a (T I)` recovers
     `t`, and pure density yields the order embedding `T f ≤ T g <=> f ≤ g`.
4. **Open left-inverse question (`T ⊨ I` vs. `T ⊬ I`) and restricted recoverability:**
   - *Open question to settle in Lean:* Does `T` admit a left inverse
     `L ∈ Completion` satisfying `L ∘ T = I`? Both outcomes are informative: a
     left inverse would yield an unexpected form of executable quotation, while
     a no-go proof cleanly separates uniform recoverability (`⊢`) from semantic
     determination (`⊨`).
   - *Candidate obstruction to test:* Using `A`'s fresh-name machine
     ([main.tex](../papers/acombinator/main.tex), Section 4.3) with two
     independent generic pairs `(r, s)` and `(r', s')`, every argument passed
     to `s` inside `T s` appears to be a closed pure term built from `G` and
     `APP` (never containing `s'`, since `k` wraps outside `T`), suggesting
     `r' (r (L_0 (T s) (s' I))) = BOT` for every pure `L_0 ≤ L` bounded by `I`,
     which would force `L ∘ T ≠ I`.
   - *Intermediate recoverability:* Also investigate recoverability restricted
     to structured classes of observers (e.g., additive observers, Scott
     closures, or observer type codes) and how it couples with `Determines`
     (Path 5).

**First milestone:** Formalize `T`, `literal`/`apply`/`eval`, `T f ≤ T g <=> f ≤ g`,
the exact `h ∘ R = T` trace theorem, and settle the left-inverse question for
`T` in `hstar-lean`.

---

### Path 2: Infinitary parametricity — lifting `Church.induction_iff` across the branching boundary

**Summary:** Test whether higher-order polymorphic casts built from `A` turn
infinitary branching invariants (such as countably branching well-founded trees
and Brouwer ordinals) into single finite experiments, generalizing
[church-order.md](church-order.md).

**Core constructions and conjectures:**

- In [ChurchInduction.lean](../Hstar/Oracle/ChurchInduction.lean), the raw
  Church numeral cast `N = ∀X. (X → X) → X → X` satisfies
  `N c I BOT = BOT <=> c ≤ V <=> ∀f x, f x ≤ x => c f x ≤ x`.
- Include a nullary leaf constructor from the outset (a signature with only an
  infinitely branching constructor has an empty well-founded part). Consider
  the Brouwer-tree / branching W-type cast
  `W_I = ∀X. ((I → X) → X) → X → X` (and optionally a unary successor as in
  `∀X. ((I → X) → X) → (X → X) → X → X`), where
  `W_I c g z = A (λr s. r (c (λu. s (g (r ∘ u))) (s z)))`.
  Even though the unquantified payload `I` occurs negatively, `W_I` is still a
  join-preserving closure (`thm:alltypes` in [main.tex](../papers/acombinator/main.tex)).
- For a countable enumerator `E` (e.g. over Scott numerals) and `z = BOT`, if
  `u n ≤ s BOT` for every `n`, then `r (u n) ≤ BOT` for every `n`, so
  `E (r ∘ u) = BOT` and `s (E (r ∘ u)) = s BOT`. Thus `s BOT` is preserved even
  across countably infinite branching.
- **Open questions to resolve:**
  1. What is the exact semantic characterization of `W_I c E BOT = BOT` (and
     guarded variants where `I` is replaced by a numeral or code closure), and
     how do we distinguish genuine well-founded trees from invariant-preserving
     partial or infinite trees?
  2. Does `W_I` capture infinitary accessibility or disjunctive/existential
     positive inductive definitions — addressing the `D ∧ Box_R` branching
     obstruction proved in [PositiveInductive.lean](../Hstar/Oracle/PositiveInductive.lean)?
  3. What finite readback / tree-repair theorem replaces `TreeRepair.lean` when
     the payload occurs negatively?

**First milestone:** Test `W_I c E BOT = BOT` on concrete finite, well-founded
infinitely branching, infinite non-well-founded, and ill-typed trees;
characterize its kernel in Lean (or exhibit an exact counterexample showing
what negative `I` leaks and how guarding `I` repairs it).

---

### Path 3: Systematic census of correlated diagram binders `C_Phi` (the `A`/`D` factory)

**Summary:** Generalize `A` (`r ∘ s ≤ I`) and `D` (`h x = BOT`) into a
systematic search over small 2- and 3-variable relational diagrams `Phi` to
find new definable combinators and crisp completed binders, separating
computational definability from logical strength.

**Core idea:** For any Horn condition `Phi(x1, ..., xk)` over `Completion`, the
correlated tuple supremum
```text
C_Phi = ⨆ { ⟨x1, ..., xk⟩ | Phi(x1, ..., xk) }
```
automatically exists in `Completion`, automatically preserves correlation
across components, and automatically satisfies the same 3-clause Horn shape as
`A` (introduction from `Phi`, naturality in callbacks, and elimination whenever
`Phi` bounds a join-preserving expression).

**Maximal-representative reduction technique:** When admissible tuples admit a
maximal representative indexed by simpler parameters, `C_Phi` can collapse
directly to an existing correlated binder. For example, for any `x, y`, the
greatest `f` mapping `x` below `y` is the step residual `λu. y ⊔ N(x) u`,
expressible directly from `D`.

**High-priority specific candidates:**

1. **Fixed-point annihilator binder `D_Y` (candidate pure-`SKJ` solution via `D`):**
   ```text
   D_Y = ⨆ { ⟨h, f⟩ | h ∘ f ≤ h  ∧  h BOT = BOT } = ⨆_f ⟨N (Y f), f⟩.
   ```
   Put `F_x y = x ⊔ N(x) y`. Then `F_x` is the greatest program mapping `x`
   below itself, its Kleene chain stabilizes at step 1 (`F_x BOT = x`,
   `F_x x = x`, so `Y F_x = x`), and every `f` satisfies `f ≤ F_{Y f}`. This
   yields the candidate pure-`SKJ` identity (to verify in Lean):
   ```text
   D_Y = ⨆_x ⟨N x, F_x⟩ = D (λh x. ⟨h, λy. x ⊔ h y⟩).
   ```
   Testing `D_Y (λh f. h (c f BOT)) = BOT` directly checks `∀f, c f BOT ≤ Y f`
   (`Church.test_Y`).
2. **Boolean-center quantifier `B_P`:**
   From [MaskBoolean.lean](../Hstar/Oracle/MaskBoolean.lean), `p ⊔ q = U ∧ p ∘ q = E`
   characterizes exact subsets of `Nat` and their complements. Define:
   ```text
   B_P = ⨆ { ⟨p, q⟩ | p ⊔ q = U  ∧  p ∘ q = E }.
   ```
   Unlike `D_Y`, distinct complementary pairs `(p, q)` form an antichain
   (raising `p` lowers `q`), so maximal-representative reduction cannot
   collapse `B_P` to `D`. `B_P` gives monotone positive access to both `n ∈ X`
   and `n ∉ X`, and `B_P f = BOT <=> ∀X ⊆ Nat, f X X^c = BOT` is exact for
   zero-tests.
   - *Key questions (separating computability from proof strength):* First,
     because Cantor space `2^Nat` is compact and finite/cofinite complements
     are dense, is `B_P` pure-`SKJ` definable? Second, even if a finite
     enumerator realizes `B_P`, what Horn rules are required to derive the
     corresponding compactness principle (`WKL_0`) *inside* the proof calculus?
     And what does its non-compact Baire-space (`Nat^Nat`) cousin give?
3. **Systematic small-diagram enumeration:**
   Write an exploratory script (in the spirit of
   [single_generator.py](../scripts/single_generator.py) and
   [rule_strategies.py](../scripts/rule_strategies.py)) enumerating small 2- and
   3-variable conditions `Phi` over `{APP, COMP, JOIN, I, BOT, TOP, V, Y, DIV}`
   (commuting pairs `f ∘ g = g ∘ f`, exact `typedef` retracts
   `r ∘ s = I ∧ s ∘ r ∘ s ∘ r = s ∘ r`, simulations `h ∘ f ≤ g ∘ h ∧ h BOT = BOT`,
   triple invariants `h (f x) ≤ h x`), applying maximal-representative
   reduction first to identify collapses to `A`/`D`, pruning trivial collapses
   to `TOP`/`BOT`, and classifying survivors into new pure-`SKJ` combinators
   versus strictly completed `Pi^1_1`/higher-order binders.

**First milestone:** Verify `D_Y = D (λh x. ⟨h, λy. x ⊔ h y⟩)` in Lean, decide
pure-`SKJ` definability (and Horn-calculus compactness) of `B_P`, and run an
initial census of small 2-variable diagrams `Phi`.

---

### Path 4: Closures on closures — observer universes and native reflection

**Summary:** Investigate closures acting on observer types and rule operators,
aiming for `T_0`, Mahlo (`KPM`), and iterated-reflection strength directly in
observer algebra without serialized set-theory syntax.

**Existing anchors and known obstructions:**

- [observer-universe.md](observer-universe.md) already constructs the finite
  closure `U` of all observer type codes (`x ∈ U f <=> ∀g, f g x ≤ g x`).
- [ObserverSelf.lean](../Hstar/Oracle/ObserverSelf.lean) already proves the
  crucial obstruction: `C B U` contains itself, and no bare monotone map on
  observer codes yields the family of endofunction types across all codes.
- [closure-universe.md](closure-universe.md) shows `C B V` has `Y` as least
  dependent section, while `TOP` prevents emptiness from encoding falsity.
- [quoting-oracle.md](quoting-oracle.md) already expresses soundness of a
  monotone rule operator `F` on quoted claims by one inequality `F G ≤ G`
  (implying `Y F ≤ G` by fixed-point induction).

**Concrete directions respecting `ObserverSelf`:**

1. **Stratified / guarded observer universes and Explicit Mathematics (`T_0`):**
   An observer universe `M` is itself an observer type (`U M = M`) whose
   members are observer types (or `Classifies` predicates as in
   [residual-hyperdoctrine.md](residual-hyperdoctrine.md)) closed under `P`,
   guarded function/dependent products (avoiding `ObserverSelf` by carrying the
   domain's negative/guard data), and inductive generation (`RuleInduction` /
   `lfpClass`).
2. **Mahlo reflection directly on observer types (and the representation challenge):**
   In [observer-types.md](observer-types.md), `F : M → M` is a single
   inequality `M ∘ (C B F) ∘ M ≤ M ∘ (C B F)`. A Mahlo reflection principle
   says every `F : M → M` has a non-empty sub-universe `U_0 ∈ M` (`M ≤ U_0`,
   `(C I U_0) ∘ M ≤ C I U_0`, `U_0 BOT ≠ TOP`) already closed under `F`.
   *Central mathematical challenge:* Existence of a countable elementary
   submodel externally (by Lowenheim-Skolem) does **not** automatically supply
   an observer code `M` or `U_0` inside `Completion` whose carrier satisfies
   the required closure and reflection equations. Constructing such an observer
   code (or identifying the exact obstruction if none exists) is the primary
   technical target of this path.
3. **Reflective closure of rule operators (`F G ≤ G`):**
   Study Feferman-style unfolding and autonomous reflection directly on
   combinators `F` representing Horn saturators: what is the smallest Horn
   principle closing `SOUND F` (`F G ≤ G`) under uniform reflection and
   transfinite iteration along `F`-proved well-orders?

**First milestone:** Build a minimal Lean model of a single guarded observer
universe closed under `P` and `lfpClass`, check whether it interprets `ID_omega`
or `T_0`, and compare its rule count and token size against the existing
callable-set presentations in [program-foundations.md](program-foundations.md).

---

### Path 5: Uniqueness, implicit determination, and cyclic Datalog collapse

**Summary:** Generalize `UniqueFix` and `Seeded` ([unique-fixed-points.md](unique-fixed-points.md))
to partial/observational determination (`Determines(f, g)`) and multi-node
progressing cycles so an E-graph proves inductive theorems without guessing
explicit induction formulas.

**Core constructions:**

1. **Observational uniqueness (`ObsUnique f g`):**
   Define `ObsUnique f g` to mean every post-fixed point `x ≤ f x` satisfies
   `g x ≤ g (Y f)` (so `ObsUnique f I <=> UniqueFix f`, while allowing auxiliary
   state of `f` to remain ambiguous whenever `g` cannot tell solutions apart).
   Crucially, `{ g | ObsUnique f g }` is upward-closed under recoverability
   (`g ⊢ g'` preserves `ObsUnique f`), pointing toward a common algebra of
   proofs and induction principles linking Path 1 and Path 5.
2. **Coinductive relation `COIND f x` (`∃y, x ≤ y ∧ y ≤ f y`):**
   Unlike the greatest fixed point operator `ν`, which fails Scott continuity
   as a combinator in `f`, the binary relation `COIND f x` is downward-closed
   in `x`, closed under binary joins in `x`, monotone in `f`, introduced by
   `x ≤ f x |- COIND f x`, and collapses via `COIND f x, UniqueFix f |- x ≤ Y f`.
   Investigate alternating `Y` (`μ`) and `COIND` (`ν`) rules (`μ`-calculus
   strength).
3. **Cyclic / size-change progress in Datalog:**
   Motivated by cyclic arithmetic (where finite proof graphs with a global
   progress condition match Peano arithmetic without explicit induction
   formulas), test whether a sparse 2-variable progress relation (`PROG`)
   tracking well-founded descent along commuting squares lets Datalog
   transitive closure collapse mutually recursive E-graph cycles directly into
   `EQUAL` and `LESS`.

**First milestone:** Formalize `ObsUnique` and `COIND` in `hstar-lean`, prove
their Horn algebra and closure under recoverability, and benchmark proof width
on operational Ackermann and mutual-recursion litmus problems against
[DomainDiscovery.lean](../Hstar/Oracle/DomainDiscovery.lean).

---

### Path 6: Native game determinacy as an infinitary quantifier-swap principle

**Summary:** Retain as a high-risk, high-reward direction whether two-player
infinite games on `Completion` strategies yield `ATR_0` through `ZFC^-`
strength from a tiny `PLAY` combinator and a single minimax quantifier-swap
rule, with no set-theory syntax.

**Core idea:**

- Every strategy `s : Nat^{<omega} → Nat` on finite Scott lists is a continuous
  map, hence an ordinary element of `Completion`.
- Playing two strategies `s1, s2` is a short recursive combinator `PLAY s1 s2`.
- Every pure `SKJ` (and every `OLESS` / `Delta^1_1`) payoff observer `w` on
  plays defines a Borel winning condition; by Martin's Borel Determinacy
  theorem (provable in `ZFC`, hence in Lean's standard axioms), every such game
  is determined:
  ```text
  (∀ s1, ∃ s2, w (PLAY s1 s2) = F)  ==>  (∃ s2, ∀ s1, w (PLAY s1 s2) = F).
  ```
- Determinacy tiers map cleanly onto proof-theoretic strength: open/clopen
  (`ATR_0`), `Sigma^0_2` (`Pi^1_1-CA_0` / `ID_{<omega}`), `Sigma^0_3` (beyond
  `Z_2`), full Borel (`ZFC^-` with `omega_1` iterates of power set).

**Open design questions:**

1. **First bottleneck — faithful strategy quantification:** How do we represent
   quantification over *total, legal* strategies faithfully in `Completion`
   while keeping the judgments small and free of heavy wrapper overhead?
2. How should the quantifier swap be packaged as a 0-2 variable Horn rule
   (e.g., via a unary predicate `NO_WIN1 w` / `HAS_WIN2 w`, or via a Skolemized
   winning-strategy witness / game-value operator in `Completion`)?
3. How cheaply do game-determinacy deductions export back to ordinary `EQUAL`
   and `LESS` facts on pure `SKJ` combinators (e.g., via Lorenzen/Hintikka game
   semantics for arithmetic)?
4. Can finite-rank determinacy (`Sigma^0_1`, `Sigma^0_2`) be proved sound in
   Lean quickly before attempting full Borel determinacy?

**First milestone:** Formalize `PLAY` and a compact total-strategy guard for
open (`Sigma^0_1`) determinacy in `Completion`, verify soundness in Lean, and
test a concrete arithmetic derivation via game strategies.

---

### Path 7: Symmetry, invariance, and optimal literal coding (cross-cutting)

**Summary:** Run continuously throughout the project to find rigidity
principles generalizing [two-probes.md](two-probes.md) and simpler, lower-cost
presentations of whatever Paths 1-6 uncover.

**Core questions:**

- **Symmetry characterizations:** Which small sets of combinators have
  centralizers or invariant subalgebras characterizing well-foundedness,
  datatypes, or substitution? (Extending `Relabel.two`, where commuting with
  `push` and `dispatch` forces `u = C B (u I)`.)
- **Bridging Layer-I minimality and Layer-II discovery:** As shown in
  [proof-discovery-and-strength.md](proof-discovery-and-strength.md),
  conservatively compiled Layer-II shortcuts cut operational Ackermann from 413
  steps / 273 subterms to 17 steps / 26 subterms. Any strong native calculus
  from Paths 1-6 should be paired with a disciplined search for low-bit-cost
  disjoint combinator tags and conservatively compiled shortcuts.
- **Automated search for compact bases:** Follow the pattern of
  [word-invariants.md](word-invariants.md) and [table-laws.md](table-laws.md):
  on restricted families of Horn clauses, run exhaustive small-basis searches
  paired with semantic countermodel pruning.

## Phased multi-day research plan

Every phase is organized into small steps that end with a **checked Lean lemma,
a clean obstruction/counterexample, or a quantified benchmark**. Abandon or
narrow any path that fails its early check rather than sinking days into a
heavy encoding.

### Phase 0: Litmus suite and submodel ceiling harness (Days 1-2)

- Pin a compact `SKJ` strength litmus suite (10-15 pure `SKJ` target equations
  or inequalities covering Tiers 0-4) in a single Lean module so every path is
  tested against the same goals.
- Build lightweight submodel-ceiling checks (pure/computable vs. completed;
  plus countermodel templates) to diagnose quickly when a candidate rule set
  cannot cross a strength barrier.
- **Exit criterion:** Litmus goals build and typecheck with `lake build`;
  baseline widths from existing calculi are recorded.

### Phase 1: Rapid proof-or-refutation sprints on four flagship conjectures (Days 3-7)

Run four independent, time-boxed sprints (adjusting schedule freely as
mathematical discoveries dictate) to settle the sharpest questions before
committing to any single framework:

1. **Sprint 1A (Path 1):** Formalize the trace observer `T` (`h ∘ R = T`), the
   calculus observer `T_SKJ` (`literal`/`apply`/`eval` and
   `T f ≤ T g <=> f ≤ g`), settle the left-inverse question for `T_SKJ`, and
   map restricted classes of recoverability.
2. **Sprint 1B (Path 3):** Verify `D_Y = D (λh x. ⟨h, λy. x ⊔ h y⟩)` in Lean,
   settle whether the Boolean-center binder `B_P` is pure-`SKJ` definable, and
   separate its computability from what Horn rules derive `WKL_0` compactness.
3. **Sprint 1C (Path 2):** Characterize `W_I c E BOT = BOT` (for the
   leaf-bearing `W_I = ∀X. ((I → X) → X) → X → X`) in Lean, testing whether it
   lifts `Church.induction_iff` to infinitary branching and separates
   well-founded trees from partial or infinite ones.
4. **Sprint 1D (Path 5):** Formalize `ObsUnique f g` and `COIND f x`, check
   their closure under recoverability `⊢`, and test whether they compress
   Ackermann or mutual-recursion proofs.

- **Pivot rule:** Any sprint that hits an unexpected obstruction records the
  obstruction as a checked counterexample module (like `ObserverSelf.lean` or
  `PositiveInductive.lean`) and feeds that insight back into the constraints
  for Phase 2.

### Phase 2: Systematic search and high-strength habitat deep-dives (Days 8-14)

Based on Phase 1 survivors, invest in the two strongest habitats plus one
automated census:

- **Automated `C_Phi` and small-Horn census (Path 3 + Path 7):** Run a bounded
  script enumerating small 2-3 variable diagrams `Phi` and small Horn rule
  templates over `SKJ` / `ObserverType`, pruning collapses and countermodels,
  and triaging surprising coincidences in Lean.
- **High-strength deep-dive A (Path 4 — Observer Universes / Reflection):**
  Prototype a guarded observer universe (and/or reflective rule-operator
  closure `F G ≤ G`) and check its exact strength (`ID_omega`, `T_0`, or Mahlo)
  and its rule/token footprint against [program-foundations.md](program-foundations.md).
- **High-strength deep-dive B (Path 6 — Game Determinacy, or best Phase 1 winner):**
  Prototype open / `Sigma^0_2` determinacy on `PLAY` (or expand whichever of
  Paths 1, 2, 3, 5 showed the strongest coincidence in Phase 1) and test
  exporting game/observer proofs back to `EQUAL` and `LESS` on the litmus suite.

### Phase 3: Synthesis, proof-width benchmarking, and saturation trials (Days 15+)

- Select the winning native foundation (or hybrid of 1-2 orthogonal native
  mechanisms, such as a pure-`SKJ` binder + one compact infinitary reflection
  or observer-universe principle).
- Prove full soundness in `Hstar.Observation.Completion` and establish both a
  rigorous proof-theoretic lower bound and concrete derivations on Tiers 0-4 of
  the litmus ladder.
- Compile Layer-II conservative shortcuts (following
  [DomainDiscovery.lean](../Hstar/Oracle/DomainDiscovery.lean)), measure proof
  width `W_{D0}` and automated saturation discovery, and compare quantitatively
  against existing ported calculi before promoting rules to downstream
  forward-chaining theories.

## Verification workflow

Every Lean module produced along these paths follows the repository's standard
discipline:

```sh
lake build Hstar.ModuleName
lake env leanchecker Hstar.ModuleName
lake test
```

Pin every new headline theorem (with `#print axioms`) via
`python3 scripts/headlines.py`, record counterexamples and negative results
with the same care as positive theorems, and keep this planning document updated
as conjectures are proved, refuted, or superseded.
