module

public import Hstar.Oracle.WorkEnvironment
public import Hstar.Oracle.WorkNativeReading

/-! # Specializing a signed test with an arbitrary shared substitution
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Flat Sequent
open Delta (Program code)
open Formal (push)
local notation "B" => Sequent.basis Program
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "E" => Expr ℕ

/-- A literal with open arguments. The Boolean flag selects the negative sign. -/
inductive Atom where
  | eq (x y : E)
  | le (negated : Bool) (x y : E)
  | strict (negated : Bool) (x : E)
  | closure (negated : Bool) (x : E)

namespace Atom

def instanceAt (σ : ℕ → Term) : Atom → Claim
  | .eq x y => .eq (x.eval σ) (y.eval σ)
  | .le false x y => .le (x.eval σ) (y.eval σ)
  | .le true x y => .nle (x.eval σ) (y.eval σ)
  | .strict false x => .yes .strict (x.eval σ)
  | .strict true x => .no .strict (x.eval σ)
  | .closure false x => .yes .closure (x.eval σ)
  | .closure true x => .no .closure (x.eval σ)

theorem supported (σ : ℕ → Term) (a : Atom) : Supported (instanceAt σ a) := by
  cases a with
  | eq => trivial
  | le n | strict n | closure n => cases n <;> simp [Supported,instanceAt]

def joined (x y : E) : E := .app (.app (.const .j) x) y

/-- A test is compiled as a signed equation. -/
def parts : Atom → Bool × E × E
  | .eq x y => (false,x,y)
  | .le b x y => (b,joined x y,y)
  | .strict b x =>
    let z := Expr.const (α := ℕ) Term.bottom
    (b,joined (.app x z) z,z)
  | .closure b x => (b,joined (.app (.const .closure) x) x,x)

def width (a : Atom) := max (Alias.width a.parts.2.1) (Alias.width a.parts.2.2)
def sign (b : Bool) (p : Term) := if b then Spell.neg p else p
def body (a : Atom) :=
  sign a.parts.1 (Spell.atom (point a.parts.2.1) (point a.parts.2.2))

theorem literal (a : Atom) (σ : ℕ → Term) :
    (read (a.instanceAt σ)).term = sign a.parts.1
      (Spell.atom (K ▹ a.parts.2.1.eval σ) (K ▹ a.parts.2.2.eval σ)) := by
  cases a with
  | eq => rfl
  | le n | strict n | closure n => cases n <;> rfl

theorem neg_comp (p q : Term) :
    code (Spell.neg p ◆ q) = code (Spell.neg (p ◆ q)) := by
  change (B).dot (negative (code p)) (code q) = negative ((B).dot (code p) (code q))
  rw [negative,negative,(B).all_dot,Shallow.Basis.lift,(B).assoc,(B).tl_push,(B).assoc]

theorem sign_comp (b : Bool) {x y t : Term} (h : code (x ◆ t) = code y) :
    code (sign b x ◆ t) = code (sign b y) := by
  cases b
  · exact h
  change code (Spell.neg x ◆ t) = code (Spell.neg y)
  rw [neg_comp]
  exact congrArg negative h

theorem specialize_body (a : Atom) (σ : ℕ → Term) {n : ℕ} (h : a.width ≤ n) :
    code (a.body ◆ (K ▹ pack n σ)) = code (read (a.instanceAt σ)).term := by
  rw [literal]
  apply sign_comp
  obtain ⟨l,r⟩ := max_le_iff.mp h
  exact ((B).atom_dot (code (point a.parts.2.1)) (code (point a.parts.2.2)) (code (K ▹ pack n σ))).trans
    (congrArg₂ (B).atom (specialize σ _ l) (specialize σ _ r))

end Atom
end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
