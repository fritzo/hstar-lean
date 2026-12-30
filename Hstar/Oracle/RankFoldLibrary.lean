module

public import Hstar.Oracle.SeededGroundList
public import Hstar.Oracle.RankFoldClauseGround

/-! # Arithmetic with two finite lists

A library specifies equations and Horn clauses. The single-predicate
arithmetic library has two computation schemes, twelve closed equations
and thirteen clauses.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace UnaryHorn

structure Library (P : Type) where
  equalities : List (Expr ℕ × Expr ℕ)
  clauses : List (Clause P)
  deriving Repr, DecidableEq

def Library.Derives {P : Type} (l : Library P) := Proof (Congruence l.equalities) l.clauses

end UnaryHorn

namespace RankFold.Clauses
open Generation.Layer (Shape)
open Reflection.Finite (Alphabet)
open Seeded.Ground (setup equalities congruence)
open Power (Ctx Env)

def library (a : Alphabet) : UnaryHorn.Library Unit :=
  ⟨equalities a,byData (setup a)⟩

theorem library_lengths (a : Alphabet) :
    (library a).equalities.length = 14 ∧ (library a).clauses.length = 13 := ⟨rfl,rfl⟩

theorem library_iff {a : Alphabet} (h : Presentation (setup a) (Seeded.Ground.equations a)) (x : Term) :
    (library a).Derives () x ↔ Proves (setup a) x := by
  simp only [UnaryHorn.Library.Derives,library,congruence]
  exact ground_iff h x

theorem polynomial {s : Shape} (h : s.based) (u : s.recursive) {Γ : Ctx}
    (p : Power.Source.Formula Γ) :
    let a := s.alphabet .identity .identity
    let goal := (library a).Derives () (LocalData.target (setup a) p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  simp only [UnaryHorn.Library.Derives,library,congruence]
  exact source (RankFold.polynomial h u) p

end RankFold.Clauses
end Hstar.Observation.Completion.Reflection
