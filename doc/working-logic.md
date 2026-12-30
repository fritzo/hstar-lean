# Signed bridges between proofs and programs

Zero-set implication is a single native order test. The same test
refutes implication when the order fails. All the rules below are
checked on finite program spellings using the
[signed extension](signed-extension.md). Bundle names are relative
to `Hstar.Observation.Completion.Reflection.Work`. A double arrow
indicates two independent Horn clauses.

## Notation

Write `f[x]` for composition, `f x` for application and `p & q` for
pointwise pairing. The projections `h,t` read the first and second
fields. Let `I` be identity, `K x` the constant returning `x`,
`BOT,TOP` the least and greatest behaviors and `DIV` the program
sending `BOT` to `BOT` and every other value to `TOP`.
Let `V` denote least closure. Define the following abbreviations.

```text
p ⊢ q        Proof(p & q)              Bad(p,q)    NProof(p & q)
ok p         p ⊢ p                     T           eq(K BOT,K BOT)
eq(f,g)      K[pairwise]   where pairwise = f & g
ord(f,g)     eq(f ⊔ g,g)               Z(f)        eq(f,BOT)
```

Here `⊔` denotes join. `Valid p` means unconditional truth and formation,
`Form p` means formation alone. An initial N on a predicate name denotes
its negative partner. In contrast, `N p` with a space denotes logical
negation of a proposition. Write `R p` for rejection of every witness
as in the [eleven clauses](eleven-clauses.md).

## Exact bridges

The [zero rules](../Hstar/Oracle/WorkZero.lean) require no logical
quantifier. `Strict f` means `f BOT = BOT`.

```text
zeros         Z(f) ⊢ Z(g)            ↔ g ≤ DIV[f]
nonzeros      Bad(Z(f),Z(g))         ↔ g ≰ DIV[f]
strictness    Z(I) ⊢ Z(f)            ↔ Strict f
              Strict f               ↔ f ≤ DIV
              Valid (N Z(f))         ↔ NStrict f
```

The first comparison forces `g` to vanish wherever `f` vanishes.
Every other input contributes the trivial bound by `TOP`. For the
last row, monotonicity gives nonvanishing everywhere from nonvanishing
at `BOT`. The [other bridges](../Hstar/Oracle/WorkBridge.lean) are

```text
equality       T ⊢ eq(f,g)            ↔ f = g
positiveOrder  T ⊢ ord(f,g)           ↔ f ≤ g
signedOrder    Bad(T,ord(f,g))        ↔ f ≰ g
constantOrder  T ⊢ N ord(K f,K g)     ↔ f ≰ g
validOrder     Valid ord(f,g)         ↔ f ≤ g
               Valid eq(f,g)          ↔ f = g
               Valid eq(V f,f)        ↔ Closure f
               Valid Z(f BOT)         ↔ Strict f
               T ⊢ p                  ↔ Valid p
signedValid    NValid ord(f,g)        ↔ f ≰ g
               NValid eq(V f,f)       ↔ NClosure f
               NValid Z(f BOT)        ↔ NStrict f
               Bad(T,p)               ↔ NValid p
```

The final row of `signedValid` requires signed proof keys. Omit that
row to restrict negative plans to unconditional truth. When automatic
contraposition is enabled, some explicit arrows duplicate plans.
Check the compiled plans before enabling both.

## Short logical steps

[WorkLogic](../Hstar/Oracle/WorkLogic.lean) checks three groups.

* `direct` precomposes a proof with any program, forms every equality
  atom, and derives `p ⊢ eq(x,x)` from `ok p`.
* `classicalRules` splits double negation elimination and substitution
  of equals, and forms `R p` from `ok p`.
* `formation` exchanges `Form p` and `ok p`, forms atoms, conjunctions,
  substitutions and rejections, reads both sides of proofs and
  exchanges formation across negation.

[WorkValid](../Hstar/Oracle/WorkValid.lean) supplies `detachment`,
`conjunction`, `asImplication` and `negativeModus`. For example the
following steps read both sides of one stored implication.

```text
Proof z, Valid h[z]    ⇒ Valid t[z]
Proof z, NValid t[z]   ⇒ NValid h[z]
NValid p[x]            ⇒ NValid p
```

[WorkNegative](../Hstar/Oracle/WorkNegative.lean) proves that a proof
key is itself a formed conjunction. `shapes` exports non-strictness
from formation and from proofs. `validity` exchanges validity of a
known proof key with validity of its first projection. This is a
second way for a negative fact to travel backward.

## Two unsafe shortcuts

`some_only` checks that `I ≰ BOT` refutes the order sequent but does
not prove its pointwise negation. Both functions return `BOT` at
`BOT`. The constants in `constantOrder` matter.
`missing_form` checks that `Bad(BOT,T)` holds even though there is no
environment refuting the consequent. `failure` proves the exact
counterexample reading when both sides are formed.

```sh
lake build Hstar.Oracle.WorkNegative Hstar.Oracle.WorkValid
lake env leanchecker Hstar.Oracle.WorkBridge Hstar.Oracle.WorkZero
```
