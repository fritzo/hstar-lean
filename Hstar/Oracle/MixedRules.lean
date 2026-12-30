module

public import Hstar.Oracle.RankFoldLibrary

/-! # Horn rules that can feed equalities back into program congruence
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed
open UnaryHorn
abbrev Pattern := Premise Unit

structure Rule where
  inputs : List Pattern
  output : Pattern
  deriving Repr, DecidableEq

inductive Fact where
  | eq : Term → Term → Fact
  | holds : Term → Fact
  deriving Repr, DecidableEq

def instanceAt (σ : ℕ → Term) : Pattern → Fact
  | .eq x y => .eq (Expr.eval σ x) (Expr.eval σ y)
  | .fact _ x => .holds (Expr.eval σ x)

def law (p : Expr ℕ × Expr ℕ) : Rule := ⟨[],.eq p.1 p.2⟩
def plain (c : Clause Unit) : Rule := ⟨c.inputs,.fact () c.output⟩
def lift (l : Library Unit) := l.equalities.map law ++ l.clauses.map plain

/-- Variables are instantiated by raw terms. The same relation proves
equations and unary facts, so a new merge can support further deductions. -/
inductive Derives (rules : List Rule) : Fact → Prop where
  | refl (x) : Derives rules (.eq x x)
  | symm {x y} : Derives rules (.eq x y) → Derives rules (.eq y x)
  | trans {x y z} : Derives rules (.eq x y) → Derives rules (.eq y z) → Derives rules (.eq x z)
  | ap {f g x y} : Derives rules (.eq f g) → Derives rules (.eq x y) →
      Derives rules (.eq (.app f x) (.app g y))
  | convert {x y} : Derives rules (.holds x) → Derives rules (.eq x y) → Derives rules (.holds y)
  | fire {c} : c ∈ rules → ∀ σ : ℕ → Term,
      (∀ p ∈ c.inputs, Derives rules (instanceAt σ p)) → Derives rules (instanceAt σ c.output)

variable {l : Library Unit} {r s : List Rule} {x y : Term} {p : Fact}

theorem Derives.weaken (i : r ⊆ s) (d : Derives r p) : Derives s p := by
  induction d with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h j => exact .trans h j
  | ap _ _ h j => exact .ap h j
  | convert _ _ h j => exact .convert h j
  | fire m σ _ h => exact .fire (i m) σ h

theorem of_equation (e : Congruence l.equalities x y) : Derives (lift l) (.eq x y) := by
  induction e with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h j => exact .trans h j
  | ap _ _ h j => exact .ap h j
  | @law p m σ =>
    exact .fire (c := law p) (List.mem_append_left _ (List.mem_map_of_mem m)) σ
      (fun _ k => by cases k)

theorem of_unary {k : Unit} (e : l.Derives k x) : Derives (lift l) (.holds x) := by
  unfold Library.Derives at e
  induction e with
  | convert _ d h => exact .convert h (of_equation d)
  | @fire c m σ tests _ h =>
    apply Derives.fire (c := plain c) (List.mem_append_right _ (List.mem_map_of_mem m)) σ
    rintro (⟨k,t⟩|⟨t,u⟩) j
    · exact h k t j
    exact of_equation (tests t u j)

end Mixed

end Hstar.Observation.Completion.Reflection
