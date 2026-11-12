# The generic pair: a proposed semantics for ABIND

**Checked adequacy and contextual retraction characterization.** See the
[generic-pair audit](generic-abind-audit.md) for exact proof status.
`GenericABind.closed_adequacy` proves both directions for the structural
head machine on every closed SKJA program, and
`GenericABind.extended_adequacy` covers atom-free extended terms.
`GenericABind.retractionInfimum` proves the contextual greatest-lower-bound
characterization. Head mismatch under lambda and the literal single-pair
head grammar have checked counterexamples. The
[reducer contracts](a-reduction-conjectures.md) give executable readback,
substitution-stable matching, bounded search, and the live section-of-TOP
equation. They also give the bound-head fast path and show why open
inspection must retain pair scopes and count residual lambdas.
The original checked claims C1–C6 are in
[a-reduction-audit.md](a-reduction-audit.md).

Notation follows Pomagma's design doc
`../pomagma-private/doc/type_constructor_design.md` and
`../pomagma-private/pomagma/theory/a.theory`. `ABIND r s. M` abbreviates
`A (λr s. M)`. TOP, BOT and DIV are ⊤, ⊥ and the greatest strict function,
and `|` is join. The design doc owns the reducer: its representation, rule
table, budgets and obligations. This file owns the semantics that the
generic-pair rules in that table assume.

## Summary

The bound pair of `ABIND r s. M` can be reduced as one *generic* admissible
pair:

- the section s is an atom: s-headed terms are head normal forms;
- the retraction r is the greatest left inverse of s.

**G5 (generic pair).** `ABIND r s. M` equals M reduced with the rules of §2,
in every context in which r and s do not occur. The checked machine takes
beta before inspecting the body of a lambda with a pending argument.
Variable-headed spines may retain several pairs as in §5.

## 1. Requirements

- **Arbitrary arguments.** `A x` must reduce for every x, as Pomagma's
  wild-term reducer requires.
- **Soundness and adequacy.** For closed SKJ terms, convergence under the
  rules must agree with convergence in H*.
- **Search is unavoidable.** By `aConstructor_head_le_iff`, `A f x₁…xₙ`
  converges iff some admissible pair makes `f r s x₁…xₙ` converge. This is Σ⁰₁,
  and `Atm` is a semi-decision procedure for it. A terminating rewrite system
  must therefore leave stuck forms.
- **Reference semantics.** Choosing `A → ⟨r,s⟩` among the certified masked
  pairs is sound and adequate by Theorem 1 and density, but it guesses
  blindly. The generic pair replaces the guess.

## 2. Rules

Terms are SKJ terms extended with `ABIND r s. M`, in which r and s are bound.
Head reduction is call-by-name. It reduces under ABIND, which is transparent
to head reduction, and it extrudes ABIND from function position:
`(ABIND r s. M) N → ABIND r s. M N`, renaming r and s away from N. β copies a
binder before entering it. So `(λx. x x) (ABIND r s. M)` yields two
independent pairs, while `ABIND r s. (λx. x x) M` shares one pair (C1.3).

A head normal form is `λz₁…zₙ. h N₁…N_k`, where h is a variable or a section s. A
closed term converges when some choice of join branches reaches a head
normal form. In particular `s N₁…N_k` converges for all N₁…N_k, so code without r
cannot distinguish s from TOP.

The retraction r is strict and waits for a head normal form
`λz₁…zₙ. h N₀ N₁ … N_k`:

| Head form | `r M` |
|---|---|
| M diverges | BOT |
| M is a join | `r` distributes |
| `h = s`, `k = n` | `N₀[TOP/z₁…zₙ] ∣ O₁ ∣ … ∣ Oₙ` |
| `h = s`, `k ≠ n` | TOP |
| `h ≠ s`: another pair's section, a bound `zᵢ`, a bare r | TOP |

Each Oᵢ is the *forwarding obligation*

```text
Oᵢ = SEMI (λzᵢ. Nᵢ[TOP/zⱼ for j ≠ i]) BOT
```

It equals BOT if `Nᵢ ⊑ zᵢ` for all z₁…zₙ, and TOP otherwise, since
`SEMI f BOT` is BOT when `f ⊑ I` and TOP otherwise (`rawSemi_cases`).
Monotonicity justifies the substitution of TOP for the other zⱼ. The
contents `N₀[TOP/z₁…zₙ]` is the least x with `N₀ ⊑ x` for all z₁…zₙ.

An operand-bound head is rejected even in an open term. The literal matcher
identifies it by comparing the head's de Bruijn index to the length of the
operand's lambda prefix. For computed heads, a rejecting exposure in the
all-BOT ambient instance also justifies a reusable TOP equation. Matching
responses retain every pair scope used by their payload and fields. If
inspection uses fresh section probes, any lambda exposed during reduction
also contributes to the arity. The two readback counterexamples and their
Lean statements are in the [reducer contracts](a-reduction-conjectures.md).

Name discharge, from a.theory (C1.2 and the greatest-section and
greatest-retraction laws):

```text
ABIND r s. M  =  M[TOP/s]    if r ∉ FV(M)
ABIND r s. M  =  M[DIV/r]    if s ∉ FV(M)
```

**Checked characterisation (G0.4).** The head machine computes
`r M = ⊓{x | M ⊑ s x}`, and TOP if there is no such x. Here ⊑ compares
Böhm trees up to η, with s treated as a free variable that only r can
recognise. Consequently `r (s x) = x` exactly. Also r is strict and
preserves joins, and r applied to another pair's section is TOP.

## 3. Why the generic pair should be maximal

- **η.** A rule that raised every application `s x y` to TOP would break η,
  since `λz. s h z` is η-equal to `s h`. Treating s as a variable keeps
  every H* equation between subterms without r. That is why cancellation
  needs forwarding obligations.
- **Forgery.** Code without s cannot produce an s-headed term. r raises
  every other head to TOP.
- **Dominance (G3).** Interpret the bound pair by an admissible SKJ pair
  (r′, s′). Each step of the rules is an upper bound of the interpreted
  step: cancellation matches `r′ (s′ x) ⊑ x`, and raising to TOP is
  trivially an upper bound. Together with the fact that substitution
  preserves unsolvability, this suggests `f r′ s′ ⊑ ABIND r s. f r s` for
  every admissible pair.
- **Approximation (G4).** Each finite observation of the generic pair
  should be made by one admissible SKJ pair built from fresh-enough markers.
  `Hereditary.closure_raw` already builds such pairs for typed bodies:
  markers for bound variables, a clock that detects the number of
  arguments, and finite η-comparison. G4 asks for the same construction
  uniformly in an arbitrary body.

## 4. Agreement with checked results

The [generic-pair audit](generic-abind-audit.md) gives the checked
contextual and head versions of these comparisons.

| Checked fact | Under the generic-pair rules |
|---|---|
| Head rule, `aConstructor_head_le_iff` | extrusion `(ABIND r s. M) N → ABIND r s. M N` |
| C1.1 NUWRAP, `aBind_head` | ABIND is transparent to head reduction |
| C1.2 constant body, `aBind_constant` | name discharge with neither r nor s |
| C1.3 strict sharing, `aBind_duplicate_strict` | shared: `r (s BOT) = BOT`; copied: `r (s′ BOT) = TOP` |
| `A B = I`, fusion `aBind_fusion` | `r ∘ s = I` by cancellation, then discharge |
| `ABIND r s. f r = f DIV`, `ABIND r s. f s = f TOP` | name discharge |
| `ABIND r s. f (s∘r) = f TOP` | `λx. s (r x)` returns an s-headed term on every argument, so it is TOP-like to f |
| T2.4, `AIndexedRewriting.confluent` | the word fragment of cancellation and mismatch |
| C2.3, `upper_rewriting_not_confluent` | s is never weakened, so the fork does not arise |
| C3.1, `aBind_section_head` | the binder's section-headed body makes the whole binder TOP |
| C3.2, `ABIND r s. λy. y (s M) = λy. y TOP` | choosing the safety pair gives `y TOP`, which also bounds every instance |
| `A c BOT TOP BOT = BOT`, `c r s = K (K I) ∣ r∘s` (`ALeastnessExample.a_lt_u`) | `K (K I) BOT TOP BOT ∣ r (s BOT) TOP BOT = BOT` |
| SEMI cases, `rawSemi_cases` | `SEMI K`: `r (λb. s h)` has `k = 0 ≠ n = 1`, giving TOP |
| Church cast rejects `λh x. x x` | `r (s x (s x))` has `k = 1 ≠ n = 0`, giving TOP |
| Church numerals are fixed | each `r (s …)` cancels |

### Worked example: T2.3 concerns values, not observations

T2.3 (`coherent_rejection_counterexample`) shows that no admissible pair has
both `r TOP = TOP` and `s BOT = TOP`. Under the rules,

```text
ABIND r s. ⟨r TOP, s BOT⟩  =  ⟨TOP, TOP⟩
```

in concrete H*. Lean proves the equality as `aBind_boxPairCallback`.
H1 gives the upper bound. For the lower bound, use the box pairs

```text
s_k x = λz₁…z_k. z_k x        r_k b = b TOP … TOP I     (k − 1 copies of TOP)
```

These satisfy `r_k ∘ s_k = I` and `r_k TOP = TOP`. Replay a successful
callback with its second field represented by a symbolic variable. If the
replay reaches the variable with a pending stack of length j, choose k > j.
The box ignores that entire stack and converges when TOP is supplied as
its final selector.

## 5. Stuck forms

A variable-headed spine can retain several pair binders. In
`λy. ABIND r s. ABIND t u. y r s t u`, all four arguments survive in
the unique head exposure. `GenericABind.single_pair_head_grammar_false`
checks this counterexample to the literal single-pair grammar.

## 6. Risks

- **Forgery (G4).** A body can measure the arity of `s x` and build a fake
  image of s. Approximating pairs must be chosen per observation, fresh
  relative to the body. G8 gives an explicit decidable adaptive family
  whose completed supremum equals A.
- **Forwarding obligations.** G0.4 must show that the table's clauses,
  including the SEMI obligations and the TOP substitution in N₀, compute the
  infimum characterisation. This includes bodies with joins and other pairs.
- **Conservativity (G1).** Contexts in the extended syntax may supply r and
  s to SKJ terms. r is not λ-definable from s, because a λ-term cannot test
  whether a head is s. So it is not obvious that H*-equal SKJ terms remain
  interchangeable.
- **Call-by-name copying.** Sharing a binder that call-by-name would copy
  changes C1.3. Hash-consing is harmless, because the binder is syntax, not
  a store effect.

## 7. Related work

- Pitts and Stark (1993), "Observable properties of higher order functions
  that dynamically create local names, or: What's new?", MFCS. Fresh names
  as atoms.
- Abramsky, Ghica, Murawski, Ong and Stark (2004), "Nominal games and full
  abstraction for the ν-calculus", LICS.
- Sumii and Pierce (2004), "A bisimulation for dynamic sealing", POPL.
- Ahmed, Findler, Siek and Wadler (2011), "Blame for all", POPL. Their
  binding moves through λ but not into arguments; blame corresponds to TOP
  here.
- Neis, Dreyer and Rossberg (2011), "Non-parametric parametricity", JFP.
- de'Liguoro and Piperno (1995). H* with nondeterminism, the order used to
  compare Böhm trees with s as a free variable.
