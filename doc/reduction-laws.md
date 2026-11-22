# Conjectured reduction laws

These targets would simplify or speed up Pomagma's `AffineStore`. None is
checked in Lean yet. Proofs here gate the implementation tasks in Pomagma's
[reducer design](../../pomagma-private/doc/reducer_design.md) and
[type constructor design](../../pomagma-private/doc/type_constructor_design.md),
which also hold the measurements. Open obligations are listed in
[todo.md](todo.md). When one is resolved, record the theorem names here and
remove its todo entry.

Equality below is equality of behaviors, or `GenericABind.Less` in both
directions where live names occur. A syntactic check in the reducer is only
a way to discover a premise. Each reducer step must remain a contextual
equation under every closing substitution.

| Law | Claim | Reducer consequence |
|---|---|---|
| RL1 | Seeded Kleene stabilization and static-argument recursion | One `Y` rule replaces V-specific recognition |
| RL2 | Closed head search decides convergence | `converges` avoids reduction under binders |
| RL3 | Three admissible pairs can attain the callback bound | One squeeze replaces six discharge rules |
| RL4 | A live retraction of a name-free closed term is DIV | Removes stuck retractions and some binders |

## RL1: recursion

**Target.** Let `fixed` be the least fixed point in `LeastFixedPoint`.

```text
s <= fixed g  and  g^(n+1) s = g^n s    ==>  fixed g = g^n s         (RL1.1)
b <= g z for every z                    ==>  b <= fixed g            (RL1.2)
fixed (λf x. C x (f x)) x = fixed (C x)                               (RL1.3)
V a x = fixed (λu. x | a u)                                           (RL1.4)
```

RL1.1 needs only monotonicity and `fixed_le_prefixed`: `g^n s` is below
`fixed g` and is a fixed point. RL1.2 follows from `fixed_unfold`. It
justifies seeding iteration with the argument-free join parts of `g`.

For RL1.3, write `G f x = C x (f x)` and `h x = fixed (C x)`. Then `h` is a
fixed point of `G`, so `fixed G <= h`. For each `x`, `fixed G x` is a fixed
point of `C x`, so `h x <= fixed G x`. The Lean statement should quantify
over behaviors `C` and `x`, and should not depend on a syntactic recognizer.

RL1.4 connects the concrete V to this form through `universal_eq_lfp`.
Together, RL1.1 to RL1.4 make V's rule an instance:

```text
x | a x = x    ==>    V a x = x
```

**Scope.** The Lean obligation is the equations above and finite-observation
completeness of unfolding `fixed`, starting from `fixed_succeeds_iff` and
`fixed_isLUB_unfold`. Whether Pomagma's lockstep scheduler is fair after V's
special cases are removed is an implementation question, tested against V
and stream programs in Pomagma.

## RL2: closed convergence

**Target.** Define a head transition system on closed terms:

```text
(λx. M) N  ->  M[N/x]            at the head, with pending arguments
λx. M      ->  M[TOP/x]          with no pending argument
M | N      ->  M   and   M | N  ->  N
TOP N      ->  TOP
```

Prove that a closed `M` converges if and only if some path reaches `TOP`.

All arguments on the stack remain closed. A closed head normal form
`λx1 ... xk. xi N1 ... Nm` reaches `TOP` by substituting `TOP` for its head
variable. The converse must show that substituting `TOP` for a binder cannot
make an unsolvable body converge.

**Scope.** This is a statement about convergence of closed SKJ terms. It
does not justify replacing `reduce` or head normal form readback. S3 in
[todo.md](todo.md) uses related closed head regions and may share its
transition system.

## RL3: three-pair squeeze

**Target.** Let `u = f DIV TOP`.

```text
u <= f I I | f DIV BOT | f BOT TOP    ==>    A f = u
```

The upper bound is `aConstructor_callback_bound`. The lower bound uses
`pair_le_aConstructor` at the admissible pairs `(I,I)`, `(DIV,BOT)`, and
`(BOT,TOP)`. The reducer needs the corresponding scoped form: for a binder
body with ambient variables and live names from other pairs, the same
premise gives contextual equality of `ABIND r s. M` and `M[DIV/r, TOP/s]`.
Start from `contextual_discharge_both`, `contextual_discharge_retraction`,
`contextual_discharge_section`, and the assigned-dominance lemmas.

The premise holds in each existing discharge shape:

| Shape of `M` | Attaining pair |
|---|---|
| neither name occurs | any |
| `r` absent | `(BOT,TOP)` |
| `s` absent | `(DIV,BOT)` |
| `λzs. s N1 ... Nk` | `(BOT,TOP)` |
| `(r X) N1 ... Nk`, with `X` free of both names | `(DIV,BOT)` |
| `C[s M1, ..., s Mk]`, with `C` free of both names | `(BOT,TOP)` |

The reducer should accept the premise when one instance already equals `u`,
or when the normalized join does. Comparing only the join misses `A (λr s. r)`
because `I | DIV` is not syntactically subsumed to `DIV`.

## RL4: closed retraction operands

**Target.** For a live retraction `r` and a de Bruijn-closed, name-free `M`,

```text
r M = DIV M                                                          (RL4.1)
```

If `M` diverges, both sides are `BOT`. If `M` converges, its head normal form
has a bound or `TOP` head, so the retraction rejects it. Reuse
`contextual_retract_reject_open`, `contextual_retraction_bottom`, and
`contextual_retraction_join`, with adequacy for atom-free terms from
`extended_adequacy`.

The scoped extension allows variables bound outside the pair's binder:

```text
ABIND r s. C[r M] = ABIND r s. C[DIV M]                              (RL4.2)
    when M contains neither pair name
    and every free variable of M is bound outside this ABIND
```

If this rewrite removes every occurrence of `r`, then `M[TOP/s]` discharges
the binder by `contextual_discharge_retraction`.

**Boundary.** RL4.2 is not an open equation for a live `r`. A variable bound
inside the binder can receive the section. In
`ABIND r s. (λz. r z) (s BOT)`, beta gives `r (s BOT) = BOT`, whereas
rewriting `r z` to `DIV z` gives `DIV (s BOT) = TOP`. Compare
`lambda_mismatch_contextual_rewrite_unsound`. Operands with names of other
pairs are outside this statement.

## Measured dead ends

Both laws below are valid. Neither is worth a reducer path on the current
sample of 3,000 closed lambda-join terms.

- **Copy squeeze.** `M[BOT/x] = M[TOP/x]` implies `(λx. M) N = M[BOT/x]`. The
  syntactic premise held for 3 of 12,411 redexes.
- **Deterministic head loops.** If `t` head-reduces to `λzs. t Ns`, then `t`
  is unsolvable. A 48-step search found none in 323 deterministic branches.
