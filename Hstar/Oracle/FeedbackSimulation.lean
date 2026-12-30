module

public import Hstar.Oracle.FeedbackMap
public import Hstar.Oracle.FeedbackRules

/-! # Combining histories of positive deductions
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Sequent Spelling LocalData
open DataTerms (value)
open Reflection.Finite (Alphabet code Program)
open Board.Unary
open Formal (push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Feedback

variable {a : Alphabet} {l m n : Log}

/-- Each record in the first log holds in the second. -/
structure Simulates (a : Alphabet) (l m : Log) : Prop where
  eq : Respects a l m
  fact : ∀ {p q}, (p, q) ∈ l.judgments → m.Entails a p q

namespace Simulates

theorem ofLists (e : l.equations ⊆ m.equations) (f : l.judgments ⊆ m.judgments) :
    Simulates a l m := ⟨fun u => m.rememberEq a (e u),fun u => m.rememberFact a (f u)⟩

theorem nil (a : Alphabet) (m : Log) : Simulates a empty m :=
  ofLists (List.nil_subset _) (List.nil_subset _)

theorem refl (a : Alphabet) (l : Log) : Simulates a l l :=
  ofLists (List.Subset.refl _) (List.Subset.refl _)

theorem addEq (a : Alphabet) (l : Log) (x y : Term) :
    Simulates a l (l.addEq x y) :=
  ofLists (List.subset_cons_of_subset _ (List.Subset.refl _)) (List.Subset.refl _)

theorem addFact (a : Alphabet) (l : Log) (p q : Raw) :
    Simulates a l (l.addFact p q) :=
  ofLists (List.Subset.refl _) (List.subset_cons_of_subset _ (List.Subset.refl _))

variable (s : Simulates a l m)
include s

theorem has {x : Term} (p : l.Has a x) : m.Has a x := Respects.has s.eq s.fact p

theorem entails {p q : Raw} (v : l.Entails a p q) : m.Entails a p q := s.has v

theorem trans (t : Simulates a m n) : Simulates a l n :=
  ⟨fun v => Respects.same t.eq (s.eq v),fun v => t.entails (s.fact v)⟩

theorem eqStep {x y : Term} (e : m.Same a x y) : Simulates a (l.addEq x y) m where
  eq := by
    intro u v q
    rcases List.mem_cons.mp q with e' | p
    · cases e'
      exact e
    exact s.eq p
  fact := s.fact

theorem factStep {p q : Raw} (u : m.Entails a p q) : Simulates a (l.addFact p q) m where
  eq := s.eq
  fact := by
    intro p' q' v
    rcases List.mem_cons.mp v with e | p
    · cases e
      exact u
    exact s.fact p

end Simulates

namespace Reach

variable {r r' : Feedback.Rules}

theorem mono (i : ∀ {b}, r.inward b → r'.inward b)
    (o : ∀ {b}, r.outward b → r'.outward b) (h : Reach a r l) : Reach a r' l := by
  induction h with
  | start => exact .start
  | learn _ u v d => exact .learn d (i u) v
  | merge _ u v d => exact .merge d (o u) v

/-- Any two histories can be replayed together. -/
theorem combine (h : Reach a r l) (k : Reach a r m) :
    ∃ n, Reach a r n ∧ Simulates a l n ∧ Simulates a m n := by
  induction h with
  | start => exact ⟨_,k,.nil _ _,.refl _ _⟩
  | learn _ u v d =>
    obtain ⟨t,p,s,j⟩ := d
    exact ⟨_,p.learn u (Respects.same s.eq v),
      (s.trans (.addFact ..)).factStep (Log.rememberFact _ _ List.mem_cons_self),
      j.trans (.addFact ..)⟩
  | merge _ u v d =>
    obtain ⟨t,p,s,j⟩ := d
    exact ⟨_,p.merge u (s.entails v),
      (s.trans (.addEq ..)).eqStep (Log.rememberEq _ _ List.mem_cons_self),
      j.trans (.addEq ..)⟩

end Reach
end Feedback

end Hstar.Observation.Completion.Reflection
