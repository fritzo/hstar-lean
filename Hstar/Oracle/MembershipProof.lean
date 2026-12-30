module

public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.MembershipBinders

/-! # Compile first-order membership derivations to arithmetic

All quantifiers in the source range over vertices, so they become
number quantifiers. Only the background graph has set sort.
-/

@[expose] public section
namespace Hstar.Membership
open Power.Base (num)
variable {n : Nat}

inductive Proof : {n : Nat} → List (Formula n) → Formula n → Type where
  | hyp {n : Nat} {l : List (Formula n)} {p : Formula n} : Proof (p :: l) p
  | weak {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l p → Proof (q :: l) p
  | impI {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof (p :: l) q → Proof l (.imp p q)
  | impE {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l (.imp p q) → Proof l p → Proof l q
  | negI {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof (p :: l) q → Proof (p :: l) (.neg q) → Proof l (.neg p)
  | negE {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l p → Proof l (.neg p) → Proof l q
  | dne {n : Nat} {l : List (Formula n)} {p : Formula n} : Proof l (.neg (.neg p)) → Proof l p
  | andI {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l p → Proof l q → Proof l (.and p q)
  | andL {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l (.and p q) → Proof l p
  | andR {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l (.and p q) → Proof l q
  | orL {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l p → Proof l (.or p q)
  | orR {n : Nat} {l : List (Formula n)} {p q : Formula n} : Proof l q → Proof l (.or p q)
  | orE {n : Nat} {l : List (Formula n)} {p q r : Formula n} :
      Proof l (.or p q) → Proof (p :: l) r → Proof (q :: l) r → Proof l r
  | iffI {n : Nat} {l : List (Formula n)} {p q : Formula n} :
      Proof (p :: l) q → Proof (q :: l) p → Proof l (.iff p q)
  | iffL {n : Nat} {l : List (Formula n)} {p q : Formula n} :
      Proof l (.iff p q) → Proof l (.imp p q)
  | iffR {n : Nat} {l : List (Formula n)} {p q : Formula n} :
      Proof l (.iff p q) → Proof l (.imp q p)
  | allI {n : Nat} {l : List (Formula n)} {b : Formula (n + 1)} :
      Proof (l.map Formula.shift) b → Proof l (.all b)
  | allE {n : Nat} {l : List (Formula n)} {b : Formula (n + 1)} (i : Fin n) :
      Proof l (.all b) → Proof l (b.fill i)
  | exI {n : Nat} {l : List (Formula n)} {b : Formula (n + 1)} (i : Fin n) :
      Proof l (b.fill i) → Proof l (.ex b)
  | exE {n : Nat} {l : List (Formula n)} {p : Formula n} {b : Formula (n + 1)} :
      Proof l (.ex b) → Proof (b :: l.map Formula.shift) p.shift → Proof l p
  | inhabited {n : Nat} {l : List (Formula n)} : Proof l (.ex (.eq 0 0))
  | refl {n : Nat} {l : List (Formula n)} (i : Fin n) : Proof l (.eq i i)
  | subst {n : Nat} {l : List (Formula n)} {i j : Fin n} (b : Formula (n + 1)) :
      Proof l (.eq i j) → Proof l (b.fill i) → Proof l (b.fill j)

theorem render_context (l : List (Formula n)) :
    (l.map Formula.shift).map Formula.render =
      (l.map Formula.render).map (Power.Source.Formula.shift num) := by
  simp only [List.map_map, Function.comp_def, Formula.render_shift]
  rfl

def Proof.render {n : Nat} {l : List (Formula n)} {p : Formula n} :
    Proof l p → Power.Source.Proof (l.map Formula.render) p.render
  | .hyp => .hyp
  | .weak d => .weak d.render
  | .impI d => .impI d.render
  | .impE d j => .impE d.render j.render
  | .negI d j => .negI d.render j.render
  | .negE d j => .negE d.render j.render
  | .dne d => .dne d.render
  | .andI d j => .andI d.render j.render
  | .andL d => .andL d.render
  | .andR d => .andR d.render
  | .orL d => .orL d.render
  | .orR d => .orR d.render
  | .orE d j k => .orE d.render j.render k.render
  | .iffI d j => .iffI d.render j.render
  | .iffL d => .iffL d.render
  | .iffR d => .iffR d.render
  | .allI d => by
    have h := d.render
    rw [render_context] at h
    exact .allI h
  | .allE i d => by
    rw [Formula.render_fill]
    exact .allE (.var (slot i)) d.render
  | .exI i d => by
    have h := d.render
    rw [Formula.render_fill] at h
    exact .exI (.var (slot i)) h
  | .exE d j => by
    have h := j.render
    rw [List.map_cons,render_context,Formula.render_shift] at h
    exact .exE d.render h
  | .inhabited => .exI .zero (.refl .zero)
  | .refl i => .refl (.var (slot i))
  | .subst b d j => by
    have h := j.render
    rw [Formula.render_fill] at h ⊢
    exact .subst b.render d.render h

end Hstar.Membership
