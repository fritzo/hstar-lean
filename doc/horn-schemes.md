# Horn schemes for induction and certificates

These three calculi give concrete instances of the [proof width problem](narrow-proofs.md).
Each line is a universally quantified scheme. A semantically valid ground
consequence need not admit a small derivation.

## Notation

Read `P ∧ Q ⟹ R` as a rule with two premises and one conclusion.
A line without premises is an axiom. Application is curried, so
`f(x,y)` means `(f x) y`. The symbol `∘` is composition, `≤` is observational
order and `=` is ambient equality. `Closed` asserts that a closed term denotes the value.
Parameters of unconditional constructor equations may be abstracted.

The combinators satisfy `I(x) = x`, `K(x,y) = x`, `F(x,y) = y`,
`B(f,g,x) = f(g(x))`, `C(f,x,y) = f(y,x)`, `S(f,g,x) = f(x,g(x))`,
`CI = C(I)`, `CB = C(B)` and `pair(x,y,f) = f(x,y)`.
Write `inr` for Scott successor. The projections are `CI(K)` and `CI(F)`.

## Scott numeral induction

The input guard `H` compares programs only on finite numerals, starting at `K`.
The last four schemes recover the base case, shift the input and apply contexts.

```text
Closed(H)
a(K) ≤ b(K) ∧ H((a ∘ inr)) ≤ H(S(s,a)) ∧ H(S(s,b)) ≤ H((b ∘ inr)) ⟹ H(a) ≤ H(b)
H(a) ≤ H(b) ⟹ a(K) ≤ b(K)
H(a) ≤ H(b) ⟹ H((a ∘ inr)) ≤ H((b ∘ inr))
H(a) ≤ H(b) ⟹ H((f ∘ a)) ≤ H((f ∘ b))
H(a) ≤ H(b) ⟹ H(S(s,a)) ≤ H(S(s,b))
```

## System F families

`Type` recognizes type families. `Real` relates a type and its realizer
packed as a pair. `Arr`, `Prod` and `All` form arrows, products and universal
types. `Nat` denotes the Church numeral type and `Enum` enumerates its numerals.

```text
Arr(a,b) = (pair(inr(K)) ∘ S((pair ∘ a),b))
Prod(a,b) = (pair(inr(inr(K))) ∘ S((pair ∘ a),b))
All(b) = (pair(inr(inr(inr(K)))) ∘ (CB(C(pair)) ∘ B)(b))
Closed(Enum)
Type(CI(K))
Type(a) ⟹ Type((a ∘ CI(F)))
Type(a) ∧ Type(b) ⟹ Type(Arr(a,b))
Type(a) ∧ Type(b) ⟹ Type(Prod(a,b))
Type(b) ⟹ Type(All(b))
Type(b) ∧ Type(a) ⟹ Type((b ∘ S((pair ∘ a),I)))
(CI(K) ∘ S((pair ∘ a),I)) = a
(CI(F) ∘ S((pair ∘ a),I)) = I
Type(b) ⟹ (Arr(a,b) ∘ f) = Arr((a ∘ f),(b ∘ f))
Type(b) ⟹ (Prod(a,b) ∘ f) = Prod((a ∘ f),(b ∘ f))
Type(b) ⟹ (All(b) ∘ f) = All((b ∘ S((pair ∘ CI(K)),(f ∘ CI(F)))))
(CI(K) ∘ S((pair ∘ CI(K)),(f ∘ CI(F)))) = CI(K)
(CI(F) ∘ S((pair ∘ CI(K)),(f ∘ CI(F)))) = (f ∘ CI(F))
Type(a) ⟹ Real(pair(Arr(a,a),I))
Type(a) ∧ Type(b) ⟹ Real(pair(Arr(Prod(a,b),a),CI(K)))
Type(a) ∧ Type(b) ⟹ Real(pair(Arr(Prod(a,b),b),CI(F)))
Type(a) ∧ Type(b) ∧ Type(c) ⟹ Real(pair(Arr(Arr(b,c),Arr(Arr(a,b),Arr(a,c))),B))
Type(a) ∧ Type(b) ∧ Type(c) ⟹ Real(pair(Arr(Arr(Prod(a,b),c),Arr(b,Arr(a,c))),(CB(C(pair)) ∘ B)))
Type(a) ∧ Type(b) ∧ Type(c) ⟹ Real(pair(Arr(Arr(a,Arr(b,c)),Arr(Arr(a,b),Arr(a,c))),S))
Type(a) ∧ Type(b) ∧ Real(pair(Arr((a ∘ CI(F)),b),p)) ⟹ Real(pair(Arr(a,All(b)),p))
Type(b) ∧ Type(c) ⟹ Real(pair(Arr(All(b),(b ∘ S((pair ∘ c),I))),I))
Real(pair(a,p)) ⟹ pair(a,p,K) = a
Real(pair(a,p)) ⟹ pair(a,p,F) = p
Real(x) ∧ Type(x(K)) ∧ Type(b) ∧ Real(pair(Arr(x(K),b),p)) ⟹ Real(pair(b,p(x(F))))
Type(a) ∧ Real(pair(a,p)) ⟹ Real(pair(All(a),p))
Type(a) ∧ Type(b) ∧ Real(pair(All(a),p)) ⟹ Real(pair((a ∘ S((pair ∘ b),I)),p))
Nat = All(Arr(Arr(CI(K),CI(K)),Arr(CI(K),CI(K))))
Enum(CI) = Enum
Real(pair(Nat,n)) ⟹ n(I,I) = I
Real(pair(Nat,n)) ⟹ CI(n) ≤ Enum
Real(pair(Arr(Nat,Nat),p)) ⟹ Enum((CI ∘ p)) ≤ Enum
Real(pair(Arr(Nat,Nat),p)) ⟹ Enum(S(C(C(p,I),I),CI)) = Enum
```

## Classical second-order arithmetic

`Form` recognizes expressions and `Thm` marks theorems. `Zero` also serves as
falsity. `Imp`, `Eq`, `Mem`, `Succ`, `Add` and `Mul` encode implication, equality,
membership, successor, addition and multiplication. `Succ` ignores its second
argument. The binder `All` also builds the set defined by its body.

```text
Zero = K(pair(inr(inr(K)),K))
Closed(Imp)
Closed(Eq)
Closed(Mem)
Closed(Succ)
Closed(Add)
Closed(Mul)
Form(Zero)
Form(CI(K))
Form(a) ⟹ Form((a ∘ CI(F)))
Form(a) ⟹ Form(All(a))
Form(a) ∧ Form(b) ⟹ Form((a ∘ S((pair ∘ b),I)))
Form(a) ∧ Form(b) ⟹ Form(Imp(a,b))
Form(a) ∧ Form(b) ⟹ Form(Eq(a,b))
Form(a) ∧ Form(b) ⟹ Form(Mem(a,b))
Form(a) ∧ Form(b) ⟹ Form(Succ(a,b))
Form(a) ∧ Form(b) ⟹ Form(Add(a,b))
Form(a) ∧ Form(b) ⟹ Form(Mul(a,b))
Form(b) ⟹ (Imp(a,b) ∘ f) = Imp((a ∘ f),(b ∘ f))
Form(b) ⟹ (Eq(a,b) ∘ f) = Eq((a ∘ f),(b ∘ f))
Form(b) ⟹ (Mem(a,b) ∘ f) = Mem((a ∘ f),(b ∘ f))
Form(b) ⟹ (Succ(a,b) ∘ f) = Succ((a ∘ f),(b ∘ f))
Form(b) ⟹ (Add(a,b) ∘ f) = Add((a ∘ f),(b ∘ f))
Form(b) ⟹ (Mul(a,b) ∘ f) = Mul((a ∘ f),(b ∘ f))
Form(b) ⟹ (All(b) ∘ f) = All((b ∘ S((pair ∘ CI(K)),(f ∘ CI(F)))))
Form(a) ∧ Form(b) ∧ Thm(a) ∧ Thm(Imp(a,b)) ⟹ Thm(b)
Form(a) ∧ Thm(a) ⟹ Thm(All(a))
Form(a) ∧ Form(b) ⟹ Thm(Imp(a,Imp(b,a)))
Form(a) ∧ Form(b) ∧ Form(c) ⟹ Thm(Imp(Imp(a,Imp(b,c)),Imp(Imp(a,b),Imp(a,c))))
Form(a) ⟹ Thm(Imp(Imp(Imp(a,Zero),Zero),a))
Form(a) ∧ Form(b) ⟹ Thm(Imp(All(a),(a ∘ S((pair ∘ b),I))))
Form(a) ⟹ Thm(Imp(a,All((a ∘ CI(F)))))
Form(a) ∧ Form(b) ⟹ Thm(Imp(All(Imp(a,b)),Imp(All(a),All(b))))
Form(a) ⟹ Thm(Eq(a,a))
Form(a) ∧ Form(b) ∧ Form(c) ⟹ Thm(Imp(Eq(a,b),Imp((c ∘ S((pair ∘ a),I)),(c ∘ S((pair ∘ b),I)))))
Thm(Eq(Zero,Add(Zero,Zero)))
Form(a) ⟹ Thm(Eq(Succ(a,a),Add(Succ(a,a),Zero)))
Form(a) ∧ Form(b) ⟹ Thm(Eq(Add(a,b),Add(Add(a,b),Zero)))
Form(a) ∧ Form(b) ⟹ Thm(Eq(Mul(a,b),Add(Mul(a,b),Zero)))
Form(a) ⟹ Thm(Imp(Eq(Succ(a,a),Zero),Zero))
Form(a) ∧ Form(b) ⟹ Thm(Imp(Eq(a,Add(a,Zero)),Imp(Eq(b,Add(b,Zero)),Imp(Eq(Succ(a,a),Succ(b,b)),Eq(a,b)))))
Form(a) ∧ Form(b) ⟹ Thm(Eq(Add(a,Succ(b,b)),Succ(Add(a,b),Add(a,b))))
Form(a) ⟹ Thm(Eq(Mul(a,Zero),Zero))
Form(a) ∧ Form(b) ⟹ Thm(Eq(Mul(a,Succ(b,b)),Add(Mul(a,b),a)))
Form(a) ∧ Form(b) ⟹ Thm(Imp(Eq(a,Add(a,Zero)),Imp((b ∘ S((pair ∘ a),I)),Mem(a,All(b)))))
Form(a) ∧ Form(b) ⟹ Thm(Imp(Eq(a,Add(a,Zero)),Imp(Mem(a,All(b)),(b ∘ S((pair ∘ a),I)))))
Form(a) ⟹ Thm(Imp(Mem(Zero,a),Imp(All(Imp(Eq(CI(K),Add(CI(K),Zero)),Imp(Mem(CI(K),(a ∘ CI(F))),Mem(Succ(CI(K),CI(K)),(a ∘ CI(F)))))),All(Imp(Eq(CI(K),Add(CI(K),Zero)),Mem(CI(K),(a ∘ CI(F))))))))
```
