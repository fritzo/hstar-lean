# Short combinators for the six conversion equations

The shorter spellings of composition and exchange give exactly the
same deductions as the compiled lambda terms. This comparison holds
in the presence of arbitrary further rules, including those that
feed facts back into program equality.

## The equations

Use application associated to the left. Let `S f g x = f x (g x)`
and `K x y = x`. Define the following abbreviations. The symbol
`∘` associates to the right.

```text
I       = S K K
B       = S (K S) K
C       = S (B B S) (K K)
f ∘ g   = B f g
```

[Short.law](../Hstar/Oracle/ShortBasis.lean) lists four equations
for reasoning with fresh variables and two absorption equations.
Here `TOP` and `BOT` are the [finite spellings](../Hstar/Constants.lean)
of the greatest and least programs.

```text
B S ∘ S ∘ S (K S)     = C (B ∘ S ∘ B S ∘ S) S
S ∘ B K               = K
C (B ∘ B) K           = B K
C B I                 = I
TOP                   = K TOP
BOT                   = K BOT
```

These equations are sufficient additions to ordinary computation
and congruence. No claim is made that a particular external library
already derives them or equates the indicated finite terms with its
named constants.

## Why changing the definitions is safe

The first two equations make pointwise application a combinatory
algebra. The third makes constant formation preserve application.
The fourth removes a fresh argument. Because the equations are
closed they continue to hold in the pointwise algebra. By
[lifting three times](../Hstar/Oracle/ShortLift.lean) we can prove
agreement of the two spellings of both combinators from their
ordinary three-argument computation laws.
[Short.valid_iff](../Hstar/Oracle/ShortExact.lean) compares the bases
in every combinatory algebra.

For a finite list of mixed equations and unary rules containing ordinary
computation, form the [quotient](../Hstar/Oracle/ShortQuotient.lean)
by all derivable equalities. In this algebra two finite programs are
equal exactly when that equation has a derivation.
[Mixed.swap](../Hstar/Oracle/ShortExchange.lean) uses the model
equivalence on this quotient to replay every proof with either basis.
`Flat.Exchange.short_arithmetic` specializes to
[the arithmetic theory with feedback](mixed-equality.md).

```sh
lake build Hstar.Oracle.ShortExchange
lake env leanchecker Hstar.Oracle.ShortLift Hstar.Oracle.ShortExchange
```
