module

public import Hstar.Oracle.RankFoldClauseModel

/-! # Instantiating the Horn clauses from proofs using iterators -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold.Clauses
open Reflection.Finite (Alphabet Program)
open Reflection.Seeded (normal observe)
open Seeded.Clauses (Label logic rule member)
open LocalData (tags)
open Board

variable {P : Type} {a : Alphabet} {holds : P → Program (tags a) → Prop}
  {accept : Program (tags a) → Prop} {k : P} {g : Reader P}
local notation "U" => Program (tags a)

private def assign (xs : List U) (i : ℕ) := xs[i]?.getD (origin (tags a))

private theorem fire
    (c : UnaryHorn.Closed (logic (byIteration k g) (observe a) (normal a)) holds)
    (l : Label) (xs : List U) :
    (rule (byIteration k g) (observe a) (normal a) l).Step holds (assign xs) :=
  c _ (member ..) _

variable (supply : ∀ m, accept m → ∃ x, g.active holds x ∧ m = g.decode x)
include supply

private theorem expand {p q w : Entry (tags a)} (d : Product accept p q w) :
    ∃ x y, g.active holds x ∧ g.active holds y ∧
      p.index = RankFold.index (g.decode x) ∧ q.index = RankFold.index (g.decode y) ∧
      w = combined p q (g.decode x) (g.decode y) := by
  obtain ⟨m,n,i,j,e,f,u,v⟩ := d
  obtain ⟨x,h,rfl⟩ := supply m i
  obtain ⟨y,l,rfl⟩ := supply n j
  exact ⟨x,y,h,l,e,f,by rw [combined,← u,← v]⟩

private theorem comprehension
    (c : UnaryHorn.Closed (logic (byIteration k g) (observe a) (normal a)) holds)
    {q w : Entry (tags a)} (u : Check accept (send (LocalData.guardQ a)) q w) :
    holds k (tuple (denial w).key (send (Sequent.absurdQ U)).key) := by
  obtain ⟨_,⟨_,l,rfl⟩,_,⟨_,r,rfl⟩,_,z,_,⟨_,m,rfl⟩,rfl⟩ := u
  obtain ⟨x₁,y₁,i₁,j₁,e₁,f₁,rfl⟩ := expand supply l
  obtain ⟨x₂,y₂,i₂,j₂,e₂,f₂,rfl⟩ := expand supply r
  obtain ⟨x₃,y₃,i₃,j₃,e₃,f₃,rfl⟩ := expand supply z
  obtain ⟨x₄,y₄,i₄,j₄,e₄,f₄,rfl⟩ := expand supply m
  cases g <;>
    exact fire c .collect [q.index,q.body,x₁,y₁,x₂,y₂,x₃,y₃,x₄,y₄]
      ⟨i₁,j₁,e₁,f₁,i₂,j₂,e₂,f₂,i₃,j₃,e₃,f₃,i₄,j₄,e₄,f₄⟩

theorem contains
    (c : UnaryHorn.Closed (logic (byIteration k g) (observe a) (normal a)) holds)
    {x : U} (d : Proof a accept x) : holds k x := by
  induction d with
  | refl p d =>
    obtain ⟨m,i,e⟩ := d
    obtain ⟨x,h,rfl⟩ := supply m i
    cases g <;> exact fire c .refl [p.index,p.body,x] ⟨h,e⟩
  | @trans x y z _ _ i j => exact fire c .trans [x,y,z] ⟨i,j⟩
  | @pull p q _ x i => exact fire c .pull [p.index,p.body,q.index,q.body,x] i
  | @left p q w u =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand supply u
    cases g <;> exact fire c .left [p.index,p.body,q.index,q.body,x,y] ⟨i,j,e,f⟩
  | @right p q w u =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand supply u
    cases g <;> exact fire c .right [p.index,p.body,q.index,q.body,x,y] ⟨i,j,e,f⟩
  | @pair p q z w u _ _ m n =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand supply u
    cases g <;> exact fire c .pair [p.index,p.body,q.index,q.body,z.index,z.body,x,y] ⟨i,j,e,f,m,n⟩
  | @intro p w m z u _ l =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand supply u
    cases g <;> exact fire c .intro [p.index,p.body,m,z,x,y] ⟨i,j,e,f,l⟩
  | @elim p w m z u _ l =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand supply u
    cases g <;> exact fire c .elim [p.index,p.body,m,z,x,y] ⟨i,j,e,f,l⟩
  | equation x => exact fire c .equation [x] trivial
  | identity => exact fire c .identity [] trivial
  | @replace p w u =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand supply u
    cases g <;> exact fire c .replace [p.index,p.body,x,y] ⟨i,j,e,f⟩
  | @collect q w u => exact comprehension supply c u
  | @close p w b z r u h _ l =>
    obtain ⟨x,y,i,j,e,f,rfl⟩ := expand supply u
    cases g <;> exact fire c .close [p.index,p.body,b,z,r,x,y] ⟨i,j,e,f,h,l⟩

end Hstar.Observation.Completion.Reflection.RankFold.Clauses
