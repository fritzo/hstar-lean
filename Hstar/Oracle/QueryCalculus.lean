module

public import Hstar.Oracle.QueryLanguage
public import Hstar.Oracle.FoldBasis

/-! # Finite derivations on program judgments

There is one rule admitting set witnesses. Its premise is an explicit
certificate selected by a parameter of the calculus. A context records
only which slots must contain generated data. No rule inspects a formula
of the source language or quantifies over semantic truth.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Power (Base Ctx)
open Power.Base
open Shallow

variable {U W : Type} {domain : Option U} {b : Basis U domain}

/-- The two binary operations are abbreviations for folds. -/
structure Iterates (b : Basis U domain) (r : U) : Prop where
  first : b.add = b.foldWith r b.i (b.dot b.k b.inr)
  second : b.mul = b.foldWith r (b.ap b.k b.zero) b.add
  drop : ∀ x y, b.sub (b.dot b.k x) y = x

/-- Closure certificates for binary programs. -/
inductive Binary (b : Basis U domain) (r : U) : U → Type where
  | ignore : Binary b r (b.dot b.k b.inr)
  | iterate {h : U} : Binary b r h → Binary b r (b.foldWith r b.i h)
  | start {h : U} : Binary b r h → Binary b r (b.foldWith r (b.ap b.k b.zero) h)

inductive Datum (b : Basis U domain) (r : U) : Ctx → U → Type where
  | here {Γ} : Datum b r (num :: Γ) b.hd
  | skip {Γ s x} : Datum b r Γ x → Datum b r (s :: Γ) (b.dot x b.tl)
  | seed {Γ} : Datum b r Γ b.zeroT
  | next {Γ x} : Datum b r Γ x → Datum b r Γ (b.succT x)
  | binary {Γ h x y} : Binary b r h → Datum b r Γ x → Datum b r Γ y →
      Datum b r Γ (b.bin h x y)

/-- The arbitrary slot needs no formation premise. -/
def Arg (b : Basis U domain) (r : U) (Γ : Ctx) (s : Base) (a : U) : Type :=
  match s with
  | num => Datum b r Γ a
  | sets => Unit

/-- A derivation of the judgment q for every environment with the indicated
data slots. The parameter A specifies the accepted witness certificates. -/
inductive Proof (L : Language b W) (r : U) (A : Ctx → W → Type) : Ctx → W → Type where
  | k {Γ} (p q) : Proof L r A Γ (L.imp p (L.imp q p))
  | dist {Γ} (p q t) : Proof L r A Γ
      (L.imp (L.imp p (L.imp q t)) (L.imp (L.imp p q) (L.imp p t)))
  | dne {Γ} (p) : Proof L r A Γ (L.imp (L.neg (L.neg p)) p)
  | pair {Γ} (p q) : Proof L r A Γ (L.imp p (L.imp q (L.meet p q)))
  | left {Γ} (p q) : Proof L r A Γ (L.imp (L.meet p q) p)
  | right {Γ} (p q) : Proof L r A Γ (L.imp (L.meet p q) q)
  | mp {Γ p q} : Proof L r A Γ (L.imp p q) → Proof L r A Γ p → Proof L r A Γ q
  | inst {Γ s a} (p) : Arg b r Γ s a →
      Proof L r A Γ (L.imp (L.bind s p) (L.pull p (b.plug a)))
  | distribute {Γ} (s p q) : Proof L r A Γ
      (L.imp (L.bind s (L.imp p q)) (L.imp (L.bind s p) (L.bind s q)))
  | vac {Γ} (s p) : Proof L r A Γ (L.imp p (L.bind s (L.pull p b.tl)))
  | gen {Γ s p} : Proof L r A (s :: Γ) p → Proof L r A Γ (L.bind s p)
  | refl {Γ} (x) : Proof L r A Γ (L.eq x x)
  | replace {Γ} (x y p) : Proof L r A Γ
      (L.imp (L.eq x y) (L.imp (L.pull p (b.plug y)) (L.pull p (b.plug x))))
  | apart {Γ} (x) : Proof L r A Γ (L.neg (L.eq (b.succT x) b.zeroT))
  | cancel {Γ} (x y) : Proof L r A Γ
      (L.imp (L.eq (b.succT x) (b.succT y)) (L.eq x y))
  | foldSeed {Γ} (f h x) : Proof L r A Γ
      (L.eq (b.bin (b.foldWith r f h) x b.zeroT) (b.dot f x))
  | foldNext {Γ} (f h x y) : Proof L r A Γ
      (L.eq (b.bin (b.foldWith r f h) x (b.succT y))
        (b.bin h (b.bin (b.foldWith r f h) x y) x))
  | induct {Γ} (p) : Proof L r A Γ (L.inductOn p)
  | collect {Γ p} : A Γ p → Proof L r A Γ (L.collect p)

/-- Admission of a witness for every query, at every rank. -/
def Unrestricted (_ : Ctx) (_ : W) := Unit

/-- A projection onto a single environment field. -/
inductive Field (b : Basis U domain) : U → Type where
  | hd : Field b b.hd
  | tail {a} : Field b a → Field b (b.dot a b.tl)

/-- A table certificate tracks both polarities. The first argument
counts the extra generated slots before the fixed parameters. A negative
table records precisely the failures. -/
inductive Table (L : Language b W) (r : U) (Γ : Ctx) : ℕ → W → Bool → Type where
  | test {n x a} : Field b a → Datum b r (List.replicate n num ++ Γ) x →
      Table L r Γ n (L.mem x a) true
  | empty {n} : Table L r Γ n L.absurd true
  | compare {n x y} : Datum b r (List.replicate n num ++ Γ) x →
      Datum b r (List.replicate n num ++ Γ) y → Table L r Γ n (L.eq x y) false
  | flip {n p v} : Table L r Γ n p v → Table L r Γ n p (!v)
  | both {n p q} : Table L r Γ n p true → Table L r Γ n q true →
      Table L r Γ n (L.meet p q) true
  | refute {n p q} : Table L r Γ n p true → Table L r Γ n q false →
      Table L r Γ n (L.imp p q) false
  | scan {n p} : Table L r Γ (n+1) p true → Table L r Γ n (L.bind num p) true

def ByTable (L : Language b W) (r : U) (Γ : Ctx) (p : W) := Table L r Γ 1 p true

end Hstar.Observation.Completion.Reflection
