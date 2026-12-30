# Compact equations for annihilator arithmetic

Use the applied equations below to check shorter spellings of the
[working theory](working-theory.md). The six logical keys share the same
few operations. The Boolean center is a separate optional construction.

## Logical keys

The simplest request is a composition of two unary programs.
Application associates to the left. Write `a[b] = B a b` for composition,
so `a[b] x = a (b x)`. Variables range over programs. Here `I x = x`,
`K x y = x`, `C f x y = f y x`, `S f g x = f x (g x)`, and
`PAIR x y f = f x y`. The least and greatest programs are `BOT` and
`TOP`. Write `Y f` for the least fixed point of `f`.

```
CI        = C I
h         = CI K
t         = CI (K I)
UNC       = C[C (B[B]) PAIR]
P         = S[B PAIR]
eq a b    = K[P a b]
deny p    = K[K[UNC p]]
neg p     = deny (p[t])
imp p q   = neg (P p (neg q))
all p     = deny (neg p)
false     = eq (K BOT) (K TOP)

HIT p     = P (deny p) false
z         = eq (S (h[t]) h) (K BOT)
u q       = q[P h ((t[t])[t])]
d q       = all (imp (u q) z)
SPEC q    = all (P (imp z (d q)) (imp (d q) z))
REQUEST q = HIT (SPEC q)

l         = h[h]
r         = t[h]
call x    = S t (x[h])
inv p     = deny (P (p[h]) (neg (eq (call l) (call r))))
PRE p b   = P (inv p) ((inv p)[b])
POST p b  = P p (eq ((Y b)[l]) ((Y b)[r]))
keep x    = P x t
SUBST p   = P (P (eq l r) (neg (neg (p[keep r])))) (p[keep l])
```

Here `h,t` are the head and tail projections. Check the argument order
`UNC p e x = p (PAIR x e)` and the shared environment
`P f g e = PAIR (f e) (g e)`. In particular `P` pairs pointwise.
The false equality has bottom on the left. The reversed induction keys
exchange `p,b`. Only the merged substitution rule needs `SUBST`.
The `cover` foundation can use `HIT (SPEC q)` directly.

[Cover.expand](../Hstar/Oracle/WorkCover.lean),
[Cover.split](../Hstar/Oracle/WorkCoverSpec.lean) and
[Compact.spec, pre, post, merged](../Hstar/Oracle/WorkCompact.lean)
prove the applied equations in the background program algebra for all
finite arguments. The equations for the helper operations are definitions.
In an extensional model one may abstract the arguments, for example
`REQUEST = HIT[SPEC]`. Different abstraction algorithms can give different
raw terms. For the syntactic transfer retain the exported definitions or
supply the applied conversions in the target algebra. A closed name
alone gives no such conversion.

## Boolean center

The floor `E` and ceiling `U` share the first coordinate `a`.
Use a fresh name such as `CENTERF` for the exported canonicalizer `F`.
Here `W f x = f x x`, `x ⊔ y` is join, and `V f x` is the least
`y` with `x ≤ y` and `f y ≤ y` in observation order.

```
sh        = C B
arrow x   = (sh (sh x))[B]
putL      = (arrow I)[arrow BOT]
putR      = (arrow BOT)[arrow I]
readR     = W[t]
hull      = V ((B W)[sh (B K)])
output    = (C S I)[sh K]
bit       = (output[hull])[CI I]
advance   = (B putR)[sh readR]
decode    = V advance (putL[bit])
miss      = sh ⊔ B
next      = B[miss]
move      = (B (sh next))[sh putR]
a         = putL I
E         = V move B a (miss BOT)
U         = V putR a
CENTERF   = (K E) ⊔ decode
```

These abbreviate the definitions in [MaskStream](../Hstar/Oracle/MaskStream.lean),
[SamplingHull](../Hstar/Oracle/SamplingHull.lean),
[MaskBoolean](../Hstar/Oracle/MaskBoolean.lean),
[MaskTabulate](../Hstar/Oracle/MaskTabulate.lean) and
[WorkCenterRead](../Hstar/Oracle/WorkCenterRead.lean).
Useful checks are `CENTERF BOT = E` and `CENTERF I = U`.
Keep the bounds by `I` in the [preservation laws](../Hstar/Oracle/WorkCenterRules.lean).

## Signed clauses

The table gives one way to omit 40 rows **when all indicated counterparts
are present**. Count from zero within each block of the
[export](../scripts/working_rules.lean). Entries correspond in order.
Assume automatic contraposition for order, strictness, closure, uniqueness,
validity and proof, with formation as an unsigned guard. First reduce
`x = BOT` to `x ≤ BOT` and `x = TOP` to `TOP ≤ x`, also for reversed
equalities. These are special cases of order. A general disequality
does not select a direction of failed order.

| Omit | Retain |
| --- | --- |
| compare 2,3 | compare 1,0 |
| invalid 0–7 | valid 1,0,5,4,7,6,9,8 |
| negative 0,1 | order 1,0 |
| nonzero 0,1 | zero 1,0 |
| dataNle 0,1 | dataLe 1,0 |
| maskFail 0,1 | maskOrder 1,0 |
| fixProof 4,5 | fixProof 1,0 |
| validKeys 2 | validKeys 0 |
| backwards 0,1 | theorems 0,3 |
| shape 3 | shape 2 |
| notUnique 0,1,3 | unique 6,10,11 |
| notUnique 8,9,15 | notUnique 7,6,14 |
| maskUnique 2,3 | maskUnique 1,0 |
| conditional 1,2 | conditional 0 for both |
| conditional 3,4 | conditional 6,5 |
| live 3,4 | live 2,1 |
| access 2,3 | access 1,0 |

The 13 explicit negative proof rows in `Menu.signed` are all covered.
Omitting them leaves the automatically generated negative proof plans
in place. To test the cost of signing proof, vary the signature too.

Keep both directions of the first-coordinate test in `access` (0 and 1)
and both unrelated rows 4 and 5. In `notUnique`, retain 2, 4–7, 10–14
and 16. Row 2 says non-uniqueness forces `TOP ≰ Y f`. Row 16 uses
idempotence and `f TOP ≰ f BOT` to exhibit two different fixed points.
Neither is the direct contrapositive of another exported row. Row 2 can
also follow in several steps from the contrapositive of row 4 via
`f TOP ≤ TOP`, provided the intermediate application is available.

Other signed rows without a direct mate include `outer` 0,1,5,
`outputs` 1–4, `signs` 0–3, `bounds` 6,7, `shape` 1,2, `constants` 0,1,
`strict` 4,5, `live` 0 and `complements` 4. In particular the constant
lifts turn failure of order into a proof of pointwise negation. Failure
of a universal proof on arbitrary inputs does not do this. This table
compares individual clauses, without asserting logical independence
or that every retained shortcut is worth its cost.

## Laws suitable for abstraction

Start with `masked` and `observe` to move tests through recursion.
All variables below range over arbitrary completed programs. Write
`J x y = x ⊔ y`, and let `DIV` send bottom to bottom and everything else
to top. The mask `M p x = (DIV[p]) ⊔ x` is addition of a fixed test.

```
rotate    r (V (g[r]) x) = Y (r[(J x)[g]])
observe   V (r[g]) (r x) ≤ r (V (g[r]) x)
split     V (f ⊔ g) x = Y ((V f)[(J x)[g]])
warm      V (f ⊔ g) (x ⊔ y) = V (f ⊔ g) (V f x ⊔ V g y)
reindex   M (p[h]) (g[h]) = (M p g)[h]
masked    M p (V (S f) x) = V (S f) (M p x)
```

[SeedFusion](../Hstar/Oracle/WorkSeedFusion.lean) proves all six from
the closure laws and the action of a mask on pointwise substitution.
In `reindex`, `h` is a free variable. The four-variable law `warm`
permits independent closure of each seed before combining them.
Abstracting one variable in all possible ways gives three variants
per three-variable law. Abstracting twice gives twelve ordered choices
for `warm` before deduplication. Test that family separately.

[General observer fusion](../Hstar/Oracle/WorkFusion.lean) needs the
premise `(r[g])[r] = r[f]`. Taking `r = I`, `g = K TOP` and `f = K BOT`
would otherwise equate top and bottom. The law `rotate` arranges
the premise by associativity of composition after rewriting
`V f x = Y ((J x)[f])`. No preservation of joins by `r` is assumed.
