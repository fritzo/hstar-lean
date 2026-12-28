module

/-! # Capture-free substitution from stack equations

The carrier may be the quotient of ground terms by provable equality.
No function extensionality or interpretation of the operators is required.
-/

@[expose] public section

namespace Hstar.Pomagma.Stack

inductive Expr where
  | var (i : Nat)
  | zero
  | bin (i : Fin 6) (a b : Expr)
  | bind (b : Expr)

def under (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => r i + 1

def rename (r : Nat → Nat) : Expr → Expr
  | .var i => .var (r i)
  | .zero => .zero
  | .bin i a b => .bin i (rename r a) (rename r b)
  | .bind b => .bind (rename (under r) b)

def lift (s : Nat → Expr) : Nat → Expr
  | 0 => .var 0
  | i + 1 => rename Nat.succ (s i)

def subst (s : Nat → Expr) : Expr → Expr
  | .var i => s i
  | .zero => .zero
  | .bin i a b => .bin i (subst s a) (subst s b)
  | .bind b => .bind (subst (lift s) b)

def pop (a : Expr) : Nat → Expr
  | 0 => a
  | i + 1 => .var i

structure Laws (D : Type) where
  form : D → Prop
  comp : D → D → D
  hd : D
  tl : D
  id : D
  zero : D
  bin : Fin 6 → D → D → D
  bind : D → D
  push : D → D
  keep : D → D
  fhd : form hd
  ftl : ∀ a, form a → form (comp a tl)
  fzero : form zero
  fbin : ∀ i a b, form a → form b → form (bin i a b)
  fbind : ∀ a, form a → form (bind a)
  assoc : ∀ a b c, comp (comp a b) c = comp a (comp b c)
  unit : ∀ a, comp a id = a
  czero : ∀ f, comp zero f = zero
  cbin : ∀ i a b f, form b → comp (bin i a b) f = bin i (comp a f) (comp b f)
  cbind : ∀ a f, form a → comp (bind a) f = bind (comp a (keep f))
  hp : ∀ a, comp hd (push a) = a
  tp : ∀ a, comp tl (push a) = id
  hk : ∀ f, comp hd (keep f) = hd
  tk : ∀ f, comp tl (keep f) = comp f tl

namespace Laws

variable {D : Type} (L : Laws D)

def slot : Nat → D
  | 0 => L.hd
  | n + 1 => L.comp (slot n) L.tl

def encode : Expr → D
  | .var i => L.slot i
  | .zero => L.zero
  | .bin i a b => L.bin i (encode a) (encode b)
  | .bind b => L.bind (encode b)

theorem formation (a : Expr) : L.form (L.encode a) := by
  induction a with
  | var i =>
    rw [encode]
    induction i with
    | zero => exact L.fhd
    | succ i ih => exact L.ftl _ ih
  | zero => exact L.fzero
  | bin i a b ha hb => exact L.fbin i _ _ ha hb
  | bind b hb => exact L.fbind _ hb

theorem change_vars (r : Nat → Nat) (f : D)
    (h : ∀ i, L.comp (L.slot i) f = L.slot (r i)) (a : Expr) :
    L.comp (L.encode a) f = L.encode (rename r a) := by
  induction a generalizing r f with
  | var i => exact h i
  | zero => exact L.czero _
  | bin i a b ha hb =>
    rw [encode, L.cbin _ _ _ _ (L.formation b), ha r f h, hb r f h, rename, encode]
  | bind b hb =>
    rw [encode, L.cbind _ _ (L.formation b), rename, encode]
    apply congrArg L.bind
    apply hb
    rintro (_ | i)
    · exact L.hk _
    rw [slot, L.assoc, L.tk, ← L.assoc, h, under, slot]

theorem weaken (a : Expr) :
    L.comp (L.encode a) L.tl = L.encode (rename Nat.succ a) :=
  L.change_vars _ _ (fun _ => rfl) a

theorem substitute (s : Nat → Expr) (f : D)
    (h : ∀ i, L.comp (L.slot i) f = L.encode (s i)) (a : Expr) :
    L.comp (L.encode a) f = L.encode (subst s a) := by
  induction a generalizing s f with
  | var i => exact h i
  | zero => exact L.czero _
  | bin i a b ha hb =>
    rw [encode, L.cbin _ _ _ _ (L.formation b), ha s f h, hb s f h, subst, encode]
  | bind b hb =>
    rw [encode, L.cbind _ _ (L.formation b), subst, encode]
    apply congrArg L.bind
    apply hb
    rintro (_ | i)
    · exact L.hk _
    rw [slot, L.assoc, L.tk, ← L.assoc, h, L.weaken, lift]

theorem specialize (b a : Expr) :
    L.comp (L.encode b) (L.push (L.encode a)) = L.encode (subst (pop a) b) := by
  apply L.substitute
  rintro (_ | i)
  · exact L.hp _
  rw [slot, L.assoc, L.tp, L.unit, pop, encode]

end Laws
end Hstar.Pomagma.Stack
