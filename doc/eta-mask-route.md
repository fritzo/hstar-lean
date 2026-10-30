# Hereditary eta masks and effective pair certificates

**A remains open.** This is a possible alternative to proving completeness
of the seven original generators. Observation retention and admissibility
are proved; the proposed normalization step is not.

## Checked approximation

Write `(a → b) f x = b (f (a x))`, and define finite SKJ masks

```text
q₀ f x = f BOT,
qₙ₊₁ = qₙ → qₙ.
```

`MaskRank.lean` proves that these masks lie below I and preserve TOP. Their
arrow depth is n. Depth is preserved by composition and can be decreased.
The sequence is not asserted to be monotone.

`MaskReplace.lean` permits mask insertion at arbitrary program positions,
with the same source program retained under application and duplication.
`MaskObservation.lean::Within.mask_observe` proves that depth `3 * fuel`
suffices to retain a successful source head computation of length fuel.
Stack arguments may be independently masked at the same depth. Peeling S,
B, or W consumes at most three mask layers; finite joins retain the
successful branch. The proof does not bound the replacement's running time.

`MaskDensity.lean` gives the consequences needed for pairs:

- `etaMask_pair_admissible`: if `r ∘ s ≤ I`, then
  `(qₙ r) ∘ (qₙ s) ≤ I` for every n, by downward closure.
- `etaMask_pair_context`: every successful context of `⟨r,s⟩` succeeds on
  `⟨qₙ r,qₙ s⟩` for every sufficiently large n. One n is shared by all
  occurrences of both fields, including duplication.
- `A_eq_sSup_etaMasked`: for every prescribed minimum depth, the completed
  supremum of these masked admissible pairs is exactly A.
- `denote_etaMask`: the displayed recursion has the explicit finite term
  implementation `Term.etaMask n`.
- `ProjectionNormalForms.lean` constructs a terminating normalizer for the
  action of every finite projection built from BOT, I, joins, and arrows on
  finite normal trees. Its substitution operation keeps one neutral head
  variable and recurses structurally in the projection and source syntax.
- `MaskedNormalForms.lean::Bohm.etaMask` specializes this construction to
  the masks above. Both fields therefore have explicitly computed finite
  normal forms. `masked_normal_pair_context` retains an entire source
  context at every sufficiently large common depth, and
  `masked_normal_pair_admissible` preserves admissibility.

This avoids an assumption that Scott compact points are SKJ-definable.
It does not supply an effective test for admissibility: the exact supremum
theorem still quantifies over semantically admissible source pairs.

## The next sufficient step to test

For finite normal component trees r and s, consider the open composition

```text
λx. (qₙ r) ((qₙ s) x).
```

The current experimental question is whether arbitrarily large depths
allow finite symbolic normalization, at least when the source pair is
admissible. Normalization here must produce a finite derivation using
beta, eta, join, and BOT/TOP laws, rather than merely prove semantic equality
to some normal tree. Head convergence alone is also insufficient: arguments
and bodies beneath binders must be handled.

Normalizing each field separately is now checked. Applying two resulting
normal trees can still create an untyped loop, so this does not establish
the proposed composition theorem. Ordinary simple typing is not an
adequate shortcut: even examples whose masked composites normalize to BOT
can have incompatible simple types for their separately normalized fields.
The experiments also test fresh masks inside recursive bodies, and larger
argument-erasing base masks; neither bounded test establishes termination.

If this holds, a finite normal result below I has a checked eta-comparison
certificate. Enumerating successful normalization certificates would give
an effective family of sound pairs. Finite component approximation followed
by the checked mask-density theorem would prove coverage.

Two obligations would still need actual proofs:

1. The normalization or finite-certificate density statement. Small bounded
   experiments are not evidence of termination for arbitrary programs.
   In particular, no blanket claim that every depth works is used.
2. A verified finite SKJ interpreter and enumeration for the certificate
   language. The existing finite-seed `pairClosure` theorem does not
   automatically implement arbitrary quoted syntax or proof checking.

A weaker route could use finite admissibility derivations directly,
including sound fixed-point induction, instead of requiring normalization.
That also needs a checked certificate language and a density proof.

## A proved composition case

`WideMasks.lean` proves the first nontrivial layer with a variable-width
base. Write

```text
m_N f x₁ … x_N = f BOT … BOT,
p_N = m_N → m_N.
```

For any two closed finite normal trees r and s, if N + 1 is at least
`s.rootBinders`, `oneLayerCompositeNormal N r s` computes a finite normal
form of `(p_N r) ∘ (p_N s)`. `rootBinders` counts the maximum prefix of
binders before a head, allowing joins in that prefix; it does not inspect
arguments of the head. No source admissibility assumption is needed for
normalization.

The proof in `RigidNormalForms.lean` handles finite trees whose root has a
fixed free head, possibly beneath ignored binders and joins. Normal
substitution of such values is structural in the source. Applying the
section to a masked free variable and enough BOTs produces such a value.
Its N-argument constant wrapper remains rigid, so substitution into the
retraction terminates too. The last output mask is handled by the checked
projection normalizer.

`oneLayerAdmissible` is a total Boolean test on the resulting syntax.
`oneLayerAdmissible_iff` proves its exact agreement with admissibility of
the masked pair, and `oneLayerAdmissible_of_admissible` proves acceptance
for every admissible source. Each p_N has mask rank one. This family has
not been proved dense in A, and this single layer cannot replace the
arbitrary-depth observation theorem.

The next attempted statement permits a base width depending on both
source trees and the required depth: at each prescribed arrow depth,
does some width give a finite normal form of the masked composite?
The root-binder bound above is not already an induction proof. A bounded
counterexample at depth two is

```text
δ z = z z,
r q = q (K δ),
s x y = y BOT δ δ.
```

The source composite is BOT. With width one, depth one normalizes to BOT,
whereas depth two reduces to masks applied to the δ δ loop. Depth three
again normalizes in the experiment. These calculations show why a
higher-depth bound must inspect the retraction's argument subtrees too;
the nonnormalization assertion has not been formalized in Lean.
