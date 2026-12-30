module

public import Hstar.Oracle.SourceSyntax

/-! # A natural deduction presentation of full second-order arithmetic

The nonlogical axioms follow Simpson, *Subsystems of Second Order Arithmetic*,
second edition, Definition I.2.4. The axiom rule takes the universal closure
of each body. The logic is classical natural deduction with numerical equality.
-/

@[expose] public section
namespace Hstar.Power.Source
open Base
variable {Γ : Ctx}

def Object.next (n : Object Γ num) := n.add .one

/-- Induction on membership in the set variable `i`. -/
def induction (i : Var Γ sets) : Formula Γ :=
  let n : Object (num :: Γ) num := .var .here
  let X : Object (num :: Γ) sets := .var (.there i)
  .imp (.and (.mem .zero (.var i)) (.all num (.imp (.mem n X) (.mem n.next X))))
    (.all num (.mem n X))

/-- Insert the new set slot below the distinguished number slot.
The defining formula can use every old parameter and can quantify over sets. -/
def collect (b : Formula (num :: Γ)) : Formula Γ :=
  .ex sets (.all num (.iff (.mem (.var .here) (.var (.there .here)))
    (b.rename (upRen num (fun i => .there i)))))

section
local notation "x" => (Object.var Var.here : Object [num] num)
local notation "m" => (Object.var (Var.there Var.here) : Object [num, num] num)
local notation "n" => (Object.var Var.here : Object [num, num] num)

/-- The bodies of the eight basic axioms, set induction and comprehension. -/
inductive Axiom : {Γ : Ctx} → Formula Γ → Type where
  | nonzero : Axiom (.neg (.eq (x).next .zero))
  | injective : Axiom (.imp (.eq (m).next (n).next) (.eq m n))
  | addZero : Axiom (.eq (.add x .zero) x)
  | addNext : Axiom (.eq (.add m (n).next) ((m).add n).next)
  | mulZero : Axiom (.eq (.mul x .zero) .zero)
  | mulNext : Axiom (.eq (.mul m (n).next) (.add (.mul m n) m))
  | ltZero : Axiom (.neg (.lt x .zero))
  | ltNext : Axiom (.iff (.lt m (n).next) (.or (.lt m n) (.eq m n)))
  | induct : Axiom (Γ := [sets]) (induction .here)
  | comprehend {Γ : Ctx} (b : Formula (num :: Γ)) : Axiom (collect b)

end

/-- A sentence can be used in any parameter context. -/
def emptyRen (Γ : Ctx) : Ren [] Γ := fun i => nomatch i

/-- A proof in parameter context `Γ` from a list of undischarged assumptions.
The quantifier rules introduce a fresh initial slot and shift the old variables. -/
inductive Proof : {Γ : Ctx} → List (Formula Γ) → Formula Γ → Type where
  | ax {Γ Δ : Ctx} {p : Formula Δ} : Axiom p → Proof [] (p.close.rename (emptyRen Γ))
  | hyp {Γ : Ctx} {l : List (Formula Γ)} {p : Formula Γ} : Proof (p :: l) p
  | weak {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l p → Proof (q :: l) p
  | impI {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof (p :: l) q → Proof l (.imp p q)
  | impE {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} :
      Proof l (.imp p q) → Proof l p → Proof l q
  | negI {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} :
      Proof (p :: l) q → Proof (p :: l) (.neg q) → Proof l (.neg p)
  | negE {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l p → Proof l (.neg p) → Proof l q
  | dne {Γ : Ctx} {l : List (Formula Γ)} {p : Formula Γ} : Proof l (.neg (.neg p)) → Proof l p
  | andI {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l p → Proof l q → Proof l (.and p q)
  | andL {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l (.and p q) → Proof l p
  | andR {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l (.and p q) → Proof l q
  | orL {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l p → Proof l (.or p q)
  | orR {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l q → Proof l (.or p q)
  | orE {Γ : Ctx} {l : List (Formula Γ)} {p q r : Formula Γ} :
      Proof l (.or p q) → Proof (p :: l) r → Proof (q :: l) r → Proof l r
  | iffI {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} :
      Proof (p :: l) q → Proof (q :: l) p → Proof l (.iff p q)
  | iffL {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l (.iff p q) → Proof l (.imp p q)
  | iffR {Γ : Ctx} {l : List (Formula Γ)} {p q : Formula Γ} : Proof l (.iff p q) → Proof l (.imp q p)
  | allI {Γ : Ctx} {l : List (Formula Γ)} {s : Base} {b : Formula (s :: Γ)} :
      Proof (l.map (Formula.shift s)) b → Proof l (.all s b)
  | allE {Γ : Ctx} {l : List (Formula Γ)} {s : Base} {b : Formula (s :: Γ)} (a : Object Γ s) :
      Proof l (.all s b) → Proof l (b.fill a)
  | exI {Γ : Ctx} {l : List (Formula Γ)} {s : Base} {b : Formula (s :: Γ)} (a : Object Γ s) :
      Proof l (b.fill a) → Proof l (.ex s b)
  | exE {Γ : Ctx} {l : List (Formula Γ)} {s : Base} {b : Formula (s :: Γ)} {p : Formula Γ} :
      Proof l (.ex s b) → Proof (b :: l.map (Formula.shift s)) (p.shift s) → Proof l p
  | refl {Γ : Ctx} {l : List (Formula Γ)} (a : Object Γ num) : Proof l (.eq a a)
  | subst {Γ : Ctx} {l : List (Formula Γ)} {a b : Object Γ num} (p : Formula (num :: Γ)) :
      Proof l (.eq a b) → Proof l (p.fill a) → Proof l (p.fill b)

/-- Each universal closure in the axiom list is an assumption-free theorem. -/
def Axiom.close {p : Formula Γ} (a : Axiom p) : Proof [] p.close := by
  have e : @emptyRen [] = (fun {_} i => i) := by
    funext s i
    exact nomatch i
  have d := Proof.ax (Γ := []) a
  rw [e, Formula.rename_id] at d
  exact d

def Proof.excludedMiddle {l : List (Formula Γ)} (p : Formula Γ) : Proof l (.or p (.neg p)) :=
  .dne (.negI (q := .or p (.neg p)) (.orR (.negI (q := .or p (.neg p))
    (.orL .hyp) (.weak .hyp))) .hyp)

def Proof.close : {Γ : Ctx} → {p : Formula Γ} → Proof [] p → Proof [] p.close
  | [], _, u => u
  | s :: Γ, p, u => @close Γ (.all s p) (.allI (l := []) (s := s) u)

end Hstar.Power.Source
