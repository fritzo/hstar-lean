# Changing one argument of a fold

Seven unconditional program equations suffice to derive map composition,
length preservation and tree mirror involution. The results hold on
**arbitrary program inputs**. A separate correctness proof identifies
the operations on encoded Lean lists, length-indexed vectors and trees.

## The programs

A fold takes a base case and a step. Write application by juxtaposition,
composition by `∘`, identity by `I`, and define `K x y = x`,
`B f g x = f (g x)` and `C f x y = f y x`. The following names are
abbreviations. No new symbol or relation is required.

```text
pre f   = C B f            pre f g x    = g (f x)
post f  = B f              post f g x   = f (g x)
R f     = post (pre f)     R f t z h    = t z (f h)

map f   = R (pre f)
length  = R K
mirror  = R C
```

The two changes of argument in map restore the original composition
order. Length drops the element argument of the step. Mirror swaps
the two children at every branch. The empty list, zero and the leaf
all have program `K`. The encoding intentionally forgets their types.

## Candidate equations and replay

The bundle `Variance.laws` uses zero, one or two free variables per row.
Each row abbreviates a deduction in `Work.Direct.equations`.
`Variance.eliminate` removes the entire bundle even when other rules
are added later. `Variance.certified` gives intended-model soundness.

```text
pre I = I
post I = I
pre f ∘ pre g = pre (g ∘ f)
post f ∘ post g = post (f ∘ g)
post f ∘ pre g = pre g ∘ post f
C ∘ C = I
pre f ∘ K = K
```

Each replay first needs the intermediate `post (pre f ∘ pre g)`
to obtain `R f ∘ R g = R (g ∘ f)` by the two composition laws.
Here are the remaining steps, with the arguments of that pattern
instantiated separately in each row.

| Goal's left side | After fusion | Remaining reductions |
| --- | --- | --- |
| `map f ∘ map g` | `R (pre g ∘ pre f)` | `R (pre (f ∘ g))` |
| `length ∘ map f` | `R (pre f ∘ K)` | `R K` |
| `mirror ∘ mirror` | `R (C ∘ C)` | `R I = post I = I` |

Equality congruence lifts each inner step. The commutation law is
only needed for changes at different positions, proved for arbitrary
positions by `independent`. These are sufficient derivations. A fixed
finite graph may lack the indicated compositions. Direct specialized
equations are possible shortcuts if those terms turn out to be scarce.
We have no saturation measurements for these rules.

## What the Lean translation guarantees

`Computes` requires a Horn derivation of the output equation at
every encoded input. `Computes.lists` and `Computes.vectors` take a
realization of the element function and use the same finite map program
at all lengths. `index` recovers the length index from the vector.
`reflect_tree` handles the binary tree defined in this experiment.

`eliminate_list` translates Lean's dependent `List.rec` given an encoding
of elements, an output encoding at each list, and one finite step
program verified at all encoded arguments. The program folds into a
pair, starting at the empty list paired with the encoded base case.
At each step it reconstructs the list and applies the step program to
the head, the reconstructed tail and the recursive result. It returns
the second component. This shares the tail witness across the two
components. The motive may depend on the whole list, including when
the result is a proof. The theorem gives a derivation per input using
Lean induction. It leaves open a single internal induction principle
and automatic extraction of the step program from Lean proofs.

## Review

Build both branches and use the namespace `Hstar.Observation.Completion.Reflection.Work.Variance`.
See [equations](../Hstar/Oracle/Variance.lean),
[replay](../Hstar/Oracle/VarianceReplay.lean),
[constructors](../Hstar/Oracle/VarianceData.lean),
[translation](../Hstar/Oracle/VarianceTranslation.lean) and
[recursion](../Hstar/Oracle/VarianceRecursor.lean).

```sh
lake build Hstar.Oracle.VarianceRecursor Hstar.Oracle.VarianceTranslation
lake env leanchecker Hstar.Oracle.Variance Hstar.Oracle.VarianceReplay Hstar.Oracle.VarianceData Hstar.Oracle.VarianceTranslation Hstar.Oracle.VarianceRecursor
```
