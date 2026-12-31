# Reversing a list by changing state

Two uses of one Horn rule prove that reversing twice leaves every
encoded list unchanged. Removing the list restriction makes **both**
directions of information order false. The rule works for arbitrary
transition systems and can be eliminated from proofs in an existing
[observer theory](fixed-replay.md).

## The rule

One comparison of steps is equivalent to a comparison of whole experiments.
Use application by juxtaposition, composition `∘`, identity `I`,
`B f g x = f (g x)`, `C f x y = f y x` and `L = C B`. So `L r f = f ∘ r`.
For a transition `d a z` on action `a` and state `z`, an output
`f` and a change of state `r`, use the [trace observer](trace-observers.md).

```text
T d f z = pair (f z) (λa. T d f (d a z))       least solution

(B r) ∘ d = (L r) ∘ e
-------------------------
(T d) ∘ (L r) = (L r) ∘ (T e)
```

The premise says `r (d a z) = e a (r z)`. The conclusion allows any
output experiment after the change of state. The rule also works
with order in place of equality, in either orientation. Fixing `d`
leaves two variables. The finite term
[`TraceTest.machine`](../Hstar/Oracle/TraceNaturality.lean) implements
`T`. All terms use ordinary program operations.

There is an inexpensive converse. Use the first and second projections
`hd` and `tl` to read the first successor of an experiment with identity
output. Three unconditional equations suffice.

```text
peek t a z = hd (tl (t I z) a)

peek ∘ T = I
peek ((T d) ∘ (L r)) = (B r) ∘ d
peek ((L r) ∘ (T e)) = (L r) ∘ e
```

So `T` preserves and reflects order. Reading back uses just one
unfolding at each of two nodes. Going forward uses induction.
[MachineRules](../Hstar/Oracle/MachineRules.lean) and
[MachineDecoder](../Hstar/Oracle/MachineDecoder.lean) prove signed
conservativity over any bundle satisfying `Detector.Supports`, even
under further extensions. This includes uses by contraposition.
The assumptions are stronger than the conversion equations alone.

## One law that needs a restriction

A Church list is a fold accepting an empty case and a step.
Set `K z h = z`, `D a t z h = h a (t z h)`, where `a` is the first
element and `t` encodes the tail. Use the following programs.

```text
all f = T D f K
rev t z h = t I (L ∘ h) z
```

[`Lists.all_eq`](../Hstar/Oracle/ListOrbit.lean) identifies
`all f = all g` with agreement on every finite list of **arbitrary
completed elements**. [ReverseTranslation](../Hstar/Oracle/ReverseTranslation.lean)
also checks the computational equation for Lean's `List.reverse` for
every encoding of the elements by finite terms.

To prove `all (rev ∘ rev) = all I`, find two ways to map the list
into the same action. Let `dual = L ∘ L`.

```text
left t h     = t I (dual ∘ h)
right t h    = L (C t h)
update a u h = dual (h a) (u h)
finish t z h = t h I z
```

Both maps satisfy the premise with `d = D` and `e = update`.
They agree at `K`. Applying both conclusions to `finish` and `K`
produces a shared intermediate `T update finish (left K)`.
Conversion gives `finish ∘ left = rev ∘ rev` and `finish ∘ right = I`.
[ReverseReplay](../Hstar/Oracle/ReverseReplay.lean) checks all five
conversions and the replay. These are two uses of the induction rule,
with additional conversion and congruence proofs. No claim about the
number of equivalence classes required for discovery follows yet.

Outside the domain, feed each side the same sequence of arguments.

```text
K (K K), I, I, K I, I, K x, y
```

Reversal twice returns `x` and identity returns `y`. Choose the greatest
and least programs in either order. [`Reverse.joint`](../Hstar/Oracle/ReverseSeparation.lean)
proves the restricted equality and both failures of unrestricted order
in one certified theory. It adds application monotonicity, the extreme
separation and two ordinary computation rules to `Detector.theory`.

## Review

Build the end points and check the pinned theorem statements in
[`Test/Headlines/Oracle.lean`](../Test/Headlines/Oracle.lean).

```sh
lake build Hstar.Oracle.MachineDecoder Hstar.Oracle.ReverseTranslation \
  Hstar.Oracle.ReverseSeparation Hstar.Oracle.TraceSimulation
```
