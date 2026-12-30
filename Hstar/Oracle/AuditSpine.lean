module

public import Hstar.Oracle.AuditFresh
public import Hstar.Oracle.FiniteSpine
public import Hstar.Oracle.BoardComplement
import Hstar.Oracle.AuditPrograms

/-! # Eliminating all conversion schemes on the tree presentation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
open Hstar.Observation.Completion.Reflection.Finite (Alphabet unc bin)
open Hstar.Observation.Completion.Reflection.Formal (first second pointwise push)
open Hstar.Observation.Completion.Shallow (Splits)
open Hstar.Observation.Completion.DataTerms (shift curry dispatch)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
open Reflection.Finite (spine)
open DataTerms (value)

theorem left (x y z : D) : v(.inl) ⬝ x ⬝ y ⬝ z = y ⬝ x := by
  simp only [Term.inl,close,bind,Algebra.eval]
  rfl

theorem decode_leaf (x t : Term) :
    v((spine x t).k) ⬝ v((spine x t).z) = v(.k) := by
  simp only [spine,DataTerms.cases,compose,act,Algebra.c_apply,Algebra.identity_apply,
    left,Algebra.k_apply]

theorem decode_branch (x t : Term) (y : D) :
    v((spine x t).k) ⬝ (v((spine x t).s) ⬝ y) = v(.inr) ⬝ y := by
  simp only [spine,DataTerms.cases,compose,act,Algebra.c_apply,Algebra.identity_apply,
    Algebra.b_apply,Algebra.k_apply,Algebra.pair_apply]

theorem at_open (a : Alphabet) (h : Laws Open a) {u v : Term}
    (d : Finite.Converts a u v) : Equal (.const u) (.const v) :=
  (cls_eq _ _).mp ((repr_term _).symm.trans ((equations h d).trans (repr_term _)))

theorem eliminate (x t : Term) {u v : Term} (d : Finite.Converts (spine x t) u v) :
    Equal (.const u) (.const v) :=
  at_open _ ⟨open_base,open_top,decode_leaf x t,decode_branch x t,
    fun e => False.elim e⟩ d

def audited (x t : Term) : Alphabet :=
  { spine x t with extra := fun u v => Equal (.const u) (.const v) }

theorem exact_iff (x t u v : Term) :
    Finite.Converts (audited x t) u v ↔ Equal (.const u) (.const v) := by
  refine ⟨at_open _ ?_,fun h => .extra h⟩
  refine ⟨open_base,open_top,decode_leaf x t,decode_branch x t,?_⟩
  intro f g b
  rw [repr_term,repr_term]
  exact (cls_eq _ _).mpr b

theorem valid (x t : Term) : (audited x t).Valid := by
  have b : Base Behavior := by
    refine ⟨fun e => Behavior.ext e,?_⟩
    intro z
    rw [Behavior.denote_bottom]
    exact Behavior.bot_apply _
  have c : ∀ z : Behavior, Algebra.denote .top ⬝ z = Algebra.denote .top := by
    intro z
    rw [Behavior.denote_top]
    exact Behavior.top_apply _
  refine ⟨(Finite.spine_valid x t).toSplits,?_⟩
  intro f g d
  exact congrArg embed (Equal.sound b c d (fun _ => ⊥))

theorem consistent (x t : Term) :
    let a := audited x t
    ¬ Board.Plus (Board.address a Spelling.Raw.unit) (Board.address a Spelling.Raw.absurd) := by
  intro a d
  unfold Board.address at d
  rw [Spelling.Raw.key_eq,Spelling.Raw.key_eq,Spelling.Raw.unit_eq,Spelling.Raw.absurd_eq] at d
  have h := valid x t
  exact Finite.fail_at h _ ((Board.plus_sound h d).read h (value .bottom)
    (Finite.unit_at h _))

end Hstar.Observation.Completion.Reflection.Audit
