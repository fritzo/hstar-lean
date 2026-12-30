module

public import Hstar.Oracle.SeededClauseModel

/-! # Equivalence of the clauses with both inductive predicates

Every grid proof gives an instance of a grid clause. Each product
witness then supplies exactly the six variables reserved by `combine`.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded.Clauses
open Reflection.Finite (Alphabet Program)
open LocalData Board Board.Unary
variable {a : Alphabet}
local notation "U" => Program (tags a)
local notation "P" => tuple (a := tags a)

private def assign (xs : List U) (i : ℕ) := xs[i]?.getD (origin (tags a))

private theorem expand {p q w : Entry (tags a)} (d : Product P p q w) :
    ∃ u v r b s t, Grid P (tuple (tuple p.index q.index) (Board.row u v r b s t)) ∧
      w = ⟨r,(Sequent.basis U).bin (Board.arrange u v s) p.body q.body⟩ := by
  obtain ⟨u,v,b,s,t,g,e⟩ := d
  exact ⟨u,v,w.index,b,s,t,g,by rw [← e]⟩

variable {holds : Predicate → Program (tags a) → Prop} (c : UnaryHorn.Closed (library a) holds)
include c

private theorem fire (l : Label) (xs : List U) :
    (rule byGrid (observe a) (normal a) l).Step holds (assign xs) :=
  c _ (List.mem_append_right _ (member ..)) _

private theorem align {x : U} (d : Grid P x) : holds .grid x := by
  induction d with
  | start => exact c start (.head _) (assign []) trivial
  | @both r b s t _ i => exact c both (.tail _ (.head _)) (assign [r,b,s,t]) i
  | @first x r q b s t _ i => exact c left (.tail _ (.tail _ (.head _))) (assign [r,x,q,b,s,t]) i
  | @second x r p b s t _ i =>
    exact c right (.tail _ (.tail _ (.tail _ (.head _)))) (assign [r,x,p,b,s,t]) i

private theorem common : Closed (Fused.theory a) (holds .proof) where
  refl p d := by
    obtain ⟨y,g⟩ := d
    exact fire c .refl [p.index,p.body,y] (align c g)
  trans {x y z} d e := fire c .trans [x,y,z] ⟨d,e⟩
  pull {p q} d x := fire c .pull [p.index,p.body,q.index,q.body,x] d
  left {p q w} d := by
    obtain ⟨u,v,r,b,s,t,g,rfl⟩ := expand d
    exact fire c .left [p.index,p.body,q.index,q.body,u,v,r,b,s,t] (align c g)
  right {p q w} d := by
    obtain ⟨u,v,r,b,s,t,g,rfl⟩ := expand d
    exact fire c .right [p.index,p.body,q.index,q.body,u,v,r,b,s,t] (align c g)
  pair {p q y w} d i j := by
    obtain ⟨u,v,r,b,s,t,g,rfl⟩ := expand d
    exact fire c .pair [p.index,p.body,q.index,q.body,y.index,y.body,u,v,r,b,s,t]
      ⟨align c g,i,j⟩
  intro {p w m x} d i := by
    obtain ⟨u,v,r,b,s,t,g,rfl⟩ := expand d
    exact fire c .intro [p.index,p.body,m,x,u,v,r,b,s,t] ⟨align c g,i⟩
  elim {p w m x} d i := by
    obtain ⟨u,v,r,b,s,t,g,rfl⟩ := expand d
    exact fire c .elim [p.index,p.body,m,x,u,v,r,b,s,t] ⟨align c g,i⟩
  equation x := fire c .equation [x] trivial
  identity := fire c .identity [] trivial
  replace {p w} d := by
    obtain ⟨u,v,r,b,s,t,g,rfl⟩ := expand d
    exact fire c .replace [p.index,p.body,u,v,r,b,s,t] (align c g)
  collect {q w} d := by
    obtain ⟨_,⟨_,i,rfl⟩,_,⟨_,j,rfl⟩,_,k,_,⟨_,m,rfl⟩,rfl⟩ := d
    obtain ⟨u₁,v₁,r₁,b₁,s₁,t₁,g₁,rfl⟩ := expand i
    obtain ⟨u₂,v₂,r₂,b₂,s₂,t₂,g₂,rfl⟩ := expand j
    obtain ⟨u₃,v₃,r₃,b₃,s₃,t₃,g₃,rfl⟩ := expand k
    obtain ⟨u₄,v₄,r₄,b₄,s₄,t₄,g₄,rfl⟩ := expand m
    exact fire c .collect [q.index,q.body,u₁,v₁,r₁,b₁,s₁,t₁,u₂,v₂,r₂,b₂,s₂,t₂,
      u₃,v₃,r₃,b₃,s₃,t₃,u₄,v₄,r₄,b₄,s₄,t₄]
      ⟨align c g₁,align c g₂,align c g₃,align c g₄⟩
  given i := Fin.elim0 i

private theorem contains {x : U} (h : Fused.Proof a x) : holds .proof x := by
  have d := common c
  induction h with
  | base i => exact d.contains i
  | trans _ _ i j => exact d.trans i j
  | @pull p q _ y i => exact d.pull (p := p) (q := q) i y
  | @pair p _ _ _ v _ _ i j => exact d.pair (p := p) v i j
  | intro v _ i => exact d.intro v i
  | elim v _ i => exact d.elim v i
  | @close p w f g x m e _ i =>
    obtain ⟨u,v,r,b,s,t,j,rfl⟩ := expand m
    exact fire c .close [p.index,p.body,f,g,x,u,v,r,b,s,t] ⟨align c j,e,i⟩

omit c

/-- Every program key, including keys outside the image of the translator. -/
theorem all_keys (k : Predicate) (x : U) :
    UnaryHorn.Least (library a) k x ↔ model a k x := by
  refine ⟨fun d => d _ (closed a),fun d h m => ?_⟩
  cases k with
  | grid => exact align m d
  | proof => exact contains m d

end Hstar.Observation.Completion.Reflection.Seeded.Clauses
