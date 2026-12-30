module

public import Hstar.Oracle.LoopClauseModel
public import Hstar.Oracle.RankFoldLibrary
public import Hstar.Oracle.RankFoldClauseModel

/-! # Orbit clauses on every program key

The correspondence on the quotient uses no validity assumption.
On raw terms the only hypothesis identifies the given equational
congruence with program equality.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Clauses
open Reflection.Finite (Alphabet Program)
open LocalData (tags term)
open RankFold.Clauses (combined)
open Seeded.Clauses (Label labels)
open Board

variable {b : Base} {a : Alphabet} {w : Term}
local notation "U" => Program (tags a)

private theorem expand {p q t : Entry (tags a)} (d : RankFold.Product (b.accept a) p q t) :
    ∃ x y, passes b a x ∧ passes b a y ∧
      p.index = RankFold.index (decode a x) ∧ q.index = RankFold.index (decode a y) ∧
      t = combined p q (decode a x) (decode a y) := by
  obtain ⟨_,_,⟨x,h,rfl⟩,⟨y,l,rfl⟩,e,f,u,v⟩ := d
  exact ⟨x,y,h,l,e,f,by rw [combined,decode,decode,← u,← v]⟩

private def assign (xs : List U) (i : ℕ) := xs[i]?.getD (origin (tags a))

variable {holds : Unit → Program (tags a) → Prop} (c : UnaryHorn.Closed (clauses b a w) holds)
include c

private theorem fire (l : Label) (xs : List U) :
    (rule b (RankFold.reader a) w l).Step holds (assign xs) :=
  c _ (List.mem_map_of_mem (show l ∈ labels by cases l <;> decide)) _

private theorem comprehension {q t : Entry (tags a)} (u : Check b a w (b.accept a) q t) :
    holds () (tuple (denial t).key (send (Sequent.absurdQ U)).key) := by
  obtain ⟨_,⟨_,l,rfl⟩,_,⟨_,r,rfl⟩,_,z,_,⟨_,m,rfl⟩,rfl⟩ := u
  obtain ⟨x₁,y₁,i₁,j₁,e₁,f₁,rfl⟩ := expand l
  obtain ⟨x₂,y₂,i₂,j₂,e₂,f₂,rfl⟩ := expand r
  obtain ⟨x₃,y₃,i₃,j₃,e₃,f₃,rfl⟩ := expand z
  obtain ⟨x₄,y₄,i₄,j₄,e₄,f₄,rfl⟩ := expand m
  exact fire c .collect [q.index,q.body,x₁,y₁,x₂,y₂,x₃,y₃,x₄,y₄]
    ⟨i₁,j₁,e₁,f₁,i₂,j₂,e₂,f₂,i₃,j₃,e₃,f₃,i₄,j₄,e₄,f₄⟩

private theorem contains {x : U} (d : Proof b a w (b.accept a) x) : holds () x := by
  induction d with
  | refl p d =>
    obtain ⟨_,⟨x,h,rfl⟩,e⟩ := d
    exact fire c .refl [p.index,p.body,x] ⟨h,e⟩
  | @trans x y z _ _ i j => exact fire c .trans [x,y,z] ⟨i,j⟩
  | @pull p q _ x i => exact fire c .pull [p.index,p.body,q.index,q.body,x] i
  | @left p q t u =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u
    exact fire c .left [p.index,p.body,q.index,q.body,x,y] ⟨i,j,e,f⟩
  | @right p q t u =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u
    exact fire c .right [p.index,p.body,q.index,q.body,x,y] ⟨i,j,e,f⟩
  | @pair p q z t u _ _ m n =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u
    exact fire c .pair [p.index,p.body,q.index,q.body,z.index,z.body,x,y] ⟨i,j,e,f,m,n⟩
  | @intro p t m z u _ l =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u
    exact fire c .intro [p.index,p.body,m,z,x,y] ⟨i,j,e,f,l⟩
  | @elim p t m z u _ l =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u
    exact fire c .elim [p.index,p.body,m,z,x,y] ⟨i,j,e,f,l⟩
  | equation x => exact fire c .equation [x] trivial
  | identity => exact fire c .identity [] trivial
  | @replace p t u =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand u
    exact fire c .replace [p.index,p.body,x,y] ⟨i,j,e,f⟩
  | collect u => exact comprehension c u
  | @loop p q t z s u v d _ _ _ l m n =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand d
    exact fire c .close [p.index,p.body,q.index,q.body,z,s,u,v,x,y] ⟨i,j,e,f,l,m,n⟩

omit c
variable (b a w)

theorem all_keys (x : U) :
    UnaryHorn.Least (clauses b a w) () x ↔ Proof b a w (b.accept a) x :=
  ⟨fun d => d _ (closed b a w),fun d _ h => contains h d⟩

def library (eqs : List (Expr ℕ × Expr ℕ)) : UnaryHorn.Library Unit :=
  ⟨eqs,clauses b a w⟩

variable {a w} {eqs : List (Expr ℕ × Expr ℕ)}

theorem library_iff
    (convert : ∀ x y, term a x = term a y ↔ UnaryHorn.Congruence eqs x y) (w x : Term) :
    (library b a w eqs).Derives () x ↔ Proof b a w (b.accept a) (term a x) :=
  (UnaryHorn.proof_iff (a := tags a) convert _ () x).trans (all_keys b a w _)

end Hstar.Observation.Completion.Reflection.Loop.Clauses
