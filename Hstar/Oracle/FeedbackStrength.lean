module

public import Hstar.Oracle.FeedbackRules
import Hstar.Oracle.GuardedTranslation
import Hstar.Oracle.LocalAdequacy

/-! # Proof strength and target stability under finite feedback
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

open Power (Ctx Pred Env)
variable {Γ : Ctx}

namespace Log
variable (l : Log) (a : Alphabet)

theorem term_extend : (x : Power.Term Γ .num) →
    Spelling.term (l.extend a) x = Spelling.term a x
  | .var _ => by rw [Spelling.term,Spelling.term]
  | .zero => by rw [Spelling.term,Spelling.term]; rfl
  | .succ x => by rw [Spelling.term,Spelling.term,term_extend x]; rfl
  | .add x y => by rw [Spelling.term,Spelling.term,term_extend x,term_extend y]; rfl
  | .mul x y => by rw [Spelling.term,Spelling.term,term_extend x,term_extend y]; rfl

theorem query_extend (d : Raw) {Δ : Ctx} : (p : Pred Δ) →
    query (l.extend a) d p = query a d p
  | .eq x y => by rw [query,query,term_extend,term_extend]
  | .mem x (.var _) => by rw [query,query,term_extend]
  | .mem x (.name p) => by rw [query,query,term_extend,query_extend d p]
  | .bot => by rw [query,query]
  | .meet p q => by rw [query,query,query_extend d p,query_extend d q]
  | .imp p q => by rw [query,query,query_extend d p,query_extend d q]
  | .all _ p => by rw [query,query,query_extend d p]

theorem target_extend (p : Pred Γ) : target (l.extend a) p = target a p := by
  rw [target,target,query_extend]
  rfl

theorem existing (i : Fin 4) :
    Consequence (l.book a) ((theory (l.extend a)).facts i).1
      ((theory (l.extend a)).facts i).2 := by
  have d := Proved.given (t := l.book a) (Fin.castAdd l.judgments.length i)
  rw [l.base] at d
  exact d

def proves (p q : Cell (Syntax (l.extend a))) := Consequence (l.book a) p q

theorem rules :
    Guarded.Rules (l.proves a) (domain (l.extend a)) (machine (l.extend a)) where
  toLogic := rebase_logic (Board.Unary.logic (l.book a))
    (LocalData.term (l.extend a) a.z) (LocalData.term (l.extend a) a.s) (LocalData.term (l.extend a) a.fold)
  seed := l.existing a 0
  next := l.existing a 1
  reads := l.existing a 2
  seeded := l.existing a 3
  collect := rebase_collection (Board.Unary.collection (l.book a))
    (LocalData.term (l.extend a) a.z) (LocalData.term (l.extend a) a.s) (LocalData.term (l.extend a) a.fold)

theorem target_iff (p : Pred Γ) :
    l.Has a (target a p) ↔
      l.proves a (context (domain (l.extend a)) Γ) (conclusion (l.extend a) p) := by
  rw [← l.target_extend a p,target]
  change l.Entails a _ _ ↔ _
  rw [l.entails_iff,LocalData.env_eq,LocalData.query_eq]
  rfl

theorem compile {p : Pred Γ} (u : Power.Deriv .full p) : l.Has a (target a p) :=
  (l.target_iff a p).mpr ((l.rules a).full u)

end Log

theorem Reach.closed {l : Log} {a : Alphabet} {r : Rules} (h : a.OrbitValid) (s : Safe r)
    (d : Reach a r l) {p : Pred []} (ρ : Env []) (u : l.Has a (target a p)) : Power.eval ρ p := by
  have c := d.correct h s
  have m := c.extendsValid h
  have g := Board.Unary.sound (tags_valid m) (c.models h) ((l.target_iff a p).mp u)
  exact (LocalData.closed_iff m p (value .bottom) ρ).mp
    (g _ (Finite.unit_at (tags_valid m) _))

end Feedback

end Hstar.Observation.Completion.Reflection
