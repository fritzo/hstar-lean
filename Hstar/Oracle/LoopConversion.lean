module

public import Hstar.Oracle.LoopStream
public import Hstar.Oracle.AuditFresh
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.FeedbackImport
public import Hstar.Oracle.RankFoldIndex

/-! # Two decoder laws give all the stream conversions
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Hstar.Algebra
open Audit (open_base act compose)
open LocalData (tags term)
open Reflection.Finite (Alphabet Program)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
variable {a : Alphabet}

/-- The open equations are later discharged by the six closed conversions.
Only the last law is local to the orbit. Seed decoding is built into term equality. -/
structure Reduction (a : Alphabet) : Prop where
  beta : ∀ {x y : Term}, v(x) = v(y) → term a x = term a y
  decode : term a (tape a ▹ (a.k ◆ a.s)) = term a (tape a ▹ Term.inr)

theorem Reduction.seed (c : Reduction a) : term a (a.k ▹ a.z) = term a Term.k := by
  have d : term a (a.k ◆ (Term.k ▹ a.z)) = term a (Term.k ▹ Term.k) :=
    LocalData.convert a .seed
  refine Eq.trans (c.beta (x := a.k ▹ a.z) (y := (a.k ◆ (Term.k ▹ a.z)) ▹ Term.k) ?_)
    (Eq.trans (congrArg (fun x => Finite.ap x (term a Term.k)) d)
      (c.beta (x := Term.k ▹ Term.k ▹ Term.k) (y := .k) ?_))
  · rw [act,act,compose,act,Algebra.k_apply]
  rw [act,act,Algebra.k_apply]

def branch (a : Alphabet) :=
  Term.c ▹ Formal.pointwise (Term.pair ◆ (Feedback.boxTerm ▹ a.z))
    (tape a ◆ DataTerms.shift a.s)

def post (a : Alphabet) := DataTerms.shift (DataTerms.shift a.s)

theorem branch_at (a : Alphabet) (x f : Audit.Open) :
    v(branch a) ⬝ x ⬝ f =
      x ⬝ (f ⬝ v(a.z)) ⬝ (v(tape a) ⬝ (v(.b) ⬝ f ⬝ v(a.s))) := by
  simp only [branch,act,Algebra.c_apply,Audit.shared,compose,Algebra.pair_apply,
    Feedback.boxTerm,Algebra.identity_apply,DataTerms.shift]

theorem observer (a : Alphabet) : v((stream a).observer) = v(branch a ◆ a.k) := by
  apply open_base.ext
  intro x
  apply open_base.ext
  intro f
  rw [stream,act,Algebra.c_apply,compose,branch_at,tape_at]

theorem first (a : Alphabet) : v(branch a ▹ .k) = v(Feedback.boxTerm ▹ a.z) := by
  apply open_base.ext
  intro f
  rw [act,branch_at,Algebra.k_apply,act,Feedback.boxTerm,act,Algebra.c_apply,
    Algebra.identity_apply]

theorem later (a : Alphabet) :
    v(branch a ◆ Term.inr) = v(post a ◆ (stream a).observer) := by
  apply open_base.ext
  intro x
  apply open_base.ext
  intro f
  rw [compose,branch_at,Audit.inj,compose,post,DataTerms.shift,act,act,Algebra.c_apply,
    Algebra.b_apply,DataTerms.shift,act,act,Algebra.c_apply,stream,act,Algebra.c_apply]

theorem advance (a : Alphabet) :
    v(post a ◆ Feedback.boxTerm) = v(Feedback.boxTerm ◆ a.s) := by
  apply open_base.ext
  intro x
  apply open_base.ext
  intro f
  simp only [compose,post,DataTerms.shift,act,Algebra.c_apply,Algebra.b_apply,
    Feedback.boxTerm,Algebra.identity_apply]

theorem Reduction.computes (c : Reduction a) : RankFold.Computes (tags a) where
  s x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro f g u
    exact c.beta (x := Term.s ▹ f ▹ g ▹ u) (y := f ▹ u ▹ (g ▹ u)) (Algebra.s_apply _ _ _)
  k x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    exact c.beta (x := Term.k ▹ f ▹ g) (y := f) (Algebra.k_apply _ _)

end Loop

end Hstar.Observation.Completion.Reflection
