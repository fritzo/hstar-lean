# No universal retraction onto the idempotents

An idempotent is a behavior g satisfying g ∘ g = g, where ∘ denotes
composition. A selector sends every input to an idempotent and fixes
every idempotent. In the concrete contextual quotient there is no
behavior p implementing a selector. This settles T4.3 even after dropping
the extra equation p p = p.

In the completed observation lattice there **is** a monotone selector.
Every monotone selector loses the same increasing limit. In particular,
there is no Scott-continuous selector, where Scott continuity means
preserving nonempty directed suprema as well as order. No completed
element realizes a selector by application either.

| Scope | Checked statement in `Hstar.Retraction` |
| --- | --- |
| Concrete programs | `no_universal_retraction`, `no_idempotent_selector`, `eventually_not_le_square` |
| Completed application | `no_completed_idempotent_selector`, `completed_eventually_not_le_square` |
| External functions on the completion | `no_scottContinuous_selector`, `selector_limit_gap` |
| Monotone construction | `select_mono`, `select_idempotent`, `select_fixed`, `select_limit_gap` |

A closure is an idempotent above identity. The universal closure operator
V still works. The argument here uses idempotents that need not be
extensive. It also requires equality for the proposed selector's outputs.
The weaker law g ∘ g ≤ g alone is outside the negative result.

## One increasing sequence

Let BOT and TOP be the least and greatest behaviors, I the identity,
and ⊔ binary join. The witness F is a finite recursive program. Write
F₀ for the constant bottom behavior, Fₙ₊₁ for one application of its
defining step to Fₙ, and F for the least fixed point. The indices
count unfoldings of the outer recursion only.

Read any input as a binary tree. A node with root mark b, left subtree
l and right subtree r is the Church pair ⟨b,⟨l,r⟩⟩, where ⟨x,y⟩ applies
its argument to x and y. Use the same projections on arbitrary inputs.
Each mark is rounded by the three-valued test SEMI to BOT, I or TOP.
Let T search the tree by taking the least fixed point of the equation

```text
T x = SEMI b ⊔ T r ⊔ T l.
```

Here b, l and r are the projections of x. An input is safe if T x ≤ I.
Let U be the least tree solving U = node I U U. Then T U = I.

On safe trees, F marks the positions strictly before some marked
position, in left subtree, root, right subtree order. The implementation
uses s = SEMI b ⊔ T r and the following equation on **all** inputs.

```text
F x = (T x) BOT ⊔ node (T r) (s U ⊔ F l) (F r)
```

An error anywhere makes the first summand TOP. On safe inputs the
first summand vanishes, and s U is U if the root or right subtree has
a mark and BOT otherwise.

Why can a *strict* initial segment operation be idempotent? Between two
distinct ordered positions there is another position. Even a lone root
mark creates a full left subtree with no last position. Applying the
operation again leaves that subtree full. A finite truncation lacks
this property.

The Lean proof works directly with behavior equations. It proves
F U = U, that T (F x) = T x on safe inputs, and both inequalities
for F (F x) = F x by finite unfolding. This avoids any assumption that
all inputs are freely generated trees. See [Tree](../Hstar/Retraction/Tree.lean),
[Fill](../Hstar/Retraction/Fill.lean) and
[Idempotent](../Hstar/Retraction/Idempotent.lean).

## What finite unfoldings force

Fix an unfolding f = Fₙ. Suppose p fixes every idempotent. Write k = p f
and assume only k ≤ k ∘ k. We will show T (k U) = BOT.

A descent step from a safe input a to a smaller bound b uses a test q
with q a = BOT. It requires f x ≤ b whenever x is safe and q x = BOT.
Build the function

```text
G x = b ⊔ DIV ((T x) BOT ⊔ q x),
```

where DIV maps BOT to BOT and every other input to TOP. Then f ≤ G.
The function G returns only b or TOP. It fixes b by monotonicity of
the tests and b ≤ a. If it ever returns TOP, it fixes TOP too.
Consequently G is idempotent. Since p is monotone and fixes G,
k a ≤ G a = b.

These steps compose. If k a ≤ b and k b ≤ c, then

```text
k a ≤ k (k a) ≤ k b ≤ c.
```

[Descent.forces](../Hstar/Retraction/Descent.lean) packages this argument.
[unfold_descent](../Hstar/Retraction/Finite.lean) constructs a finite chain
from U to an unmarked tree z for each f. At depth zero use BOT. In the
successor case reuse the previous chain twice.

1. Clear the right subtree while bounding the root by I and the left by U.
2. Clear the root by testing that the right subtree is unmarked.
3. Clear the left subtree while testing that the root and right stay clear.

The induction also shows that z bounds f on every unmarked input.
This is what allows the third step to keep the right subtree clear.
Thus k U ≤ z, giving the required observation.

## Passing to the limit

If p fixes all idempotents then p F = F, so T ((p F) U) = I.
Contextual approximation gives a finite stage with a successful
observation. Every later stage retains it by monotonicity. Hence
**every sufficiently late output k fails k ≤ k ∘ k**. The threshold
may depend on p. See [Impossible](../Hstar/Retraction/Impossible.lean).

For completed values, read just the root mark of the output on U.
It is BOT at the end of every descent and I for F U. Application to
a fixed embedded argument preserves suprema in the function position.
Thus the same contradiction needs only monotonicity, preservation of
the one limit F, and agreement on embedded concrete idempotents.
[Completed](../Hstar/Retraction/Completed.lean) checks those hypotheses
separately for completed application and for Scott-continuous functions.

## Why monotonicity alone is consistent

Squaring by composition is monotone on the completed lattice. Its fixed
points form a complete lattice by the Knaster–Tarski theorem. For each
input x, take the supremum **in that fixed-point lattice** of all
idempotents below x. The result is monotone in x and equals x when x is
idempotent. This constructs an external selector. For every monotone
selector P, writing the embedded programs without embedding symbols,

```text
supremum over n of P(Fₙ) < P(F).
```

This last supremum is in the ambient observation lattice.
[Monotone](../Hstar/Retraction/Monotone.lean) proves the strict inequality
and supplies the example.

## Review

```sh
lake build Hstar.Retraction.Monotone
lake env leanchecker Hstar.Retraction.Tree Hstar.Retraction.Fill Hstar.Retraction.Idempotent
lake env leanchecker Hstar.Retraction.Descent Hstar.Retraction.Finite Hstar.Retraction.Impossible
lake env leanchecker Hstar.Retraction.Completed Hstar.Retraction.Monotone
lake test
```
