module

public import Hstar.HOL.Representation
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Retractions for simple type definitions

Cancellation on total values characterizes the represented subset. Global
cancellation additionally supplies a bound by the completed retraction element.
The finite equational deductions below use only the shared local rules.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.HOL
open Projection Reflection Work
open Hstar.Pomagma.CompletedWorkZ2Ext
open Hstar.Pomagma.CompletedWorkZ2 (ZTRUE)
open DataTerms (value value_app)
open scoped Algebra
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "F" => (K ▹ I)

/-- A nonempty type, its carrier, and a predicate on that carrier.
The abstraction must yield a total value even outside the subset. -/
structure SubtypeData (total carrier pred : Completion → Prop) (r s : Completion) : Prop where
  inhabited : ∃ x, total x
  abstracts : ∀ y, carrier y → total (r •ₐ y)
  represents : ∀ x, total x → carrier (s •ₐ x) ∧ pred (s •ₐ x)
  cancel : ∀ x, total x → r •ₐ (s •ₐ x) = x
  onto : ∀ y, carrier y → pred y → ∃ x, total x ∧ s •ₐ x = y

variable {total carrier pred : Completion → Prop} {r s : Completion}

theorem SubtypeData.range (h : SubtypeData total carrier pred r s) {y : Completion}
    (hy : carrier y) : pred y ↔ comp s r •ₐ y = y := by
  rw [comp_apply]
  constructor
  · intro p
    obtain ⟨x,i,rfl⟩ := h.onto y hy p
    rw [h.cancel x i]
  intro e
  exact e ▸ (h.represents _ (h.abstracts y hy)).2

theorem SubtypeData.nonempty (h : SubtypeData total carrier pred r s) :
    ∃ y, carrier y ∧ pred y := by
  obtain ⟨x,i⟩ := h.inhabited
  exact ⟨_,h.represents x i⟩

def Cancels (r s : Completion) := comp r s = value I

theorem cancel_iff (r s : Completion) : Cancels r s ↔ ∀ x, r •ₐ (s •ₐ x) = x := by
  constructor
  · intro h x
    rw [← comp_apply,show comp r s = value I from h,ScottData.vi]
  intro h
  apply ext_app
  intro x
  rw [comp_apply,h,ScottData.vi]

theorem Cancels.admissible (h : Cancels r s) : pair r s ≤ A := by
  rw [A_eq_sSup_completedPairs]
  exact le_sSup ⟨r,s,le_of_eq h,rfl⟩

/-- The admissibility premise alone cannot supply cancellation. -/
theorem weak_only : comp (embed ⊥) (value I) ≤ value I ∧ ¬ Cancels (embed ⊥) (value I) := by
  have e : comp (embed ⊥) (value I) = embed ⊥ := by
    apply ext_app
    intro x
    rw [comp_apply,bot_apply,bot_apply]
  refine ⟨e.le.trans (embed_bot_le _),fun h => k_ne_bot ?_⟩
  simpa only [bot_apply] using ((cancel_iff ..).mp h (value K)).symm

theorem Cancels.idempotent (h : Cancels r s) : comp (comp s r) (comp s r) = comp s r := by
  apply ext_app
  intro x
  rw [comp_apply,comp_apply,comp_apply,(cancel_iff ..).mp h]

theorem Cancels.fixed (h : Cancels r s) (y : Completion) :
    comp s r •ₐ y = y ↔ ∃ x, s •ₐ x = y := by
  rw [comp_apply]
  refine ⟨fun i => ⟨_,i⟩,?_⟩
  rintro ⟨x,rfl⟩
  rw [(cancel_iff ..).mp h]

/-- A cancellation sequent gives the admissible pair and the range equation. -/
theorem retract_export (r s : Completion)
    (h : Z2SEQ ZTRUE (Shallow.Basis.concrete.atom (comp r s) (value I))) :
    pair r s ≤ A ∧ Z2VALID (Shallow.Basis.concrete.atom (comp (comp s r) (comp s r)) (comp s r)) :=
  let k : Cancels r s := (sequent ..).mp h
  ⟨k.admissible,z2_seq_true_to_valid ((sequent ..).mpr k.idempotent)⟩

def diag := Term.w ▹ Term.pair
def fst := Formal.first

theorem diag_at (x : Completion) : value diag •ₐ x = pair x x := by
  rw [diag,value_app]
  exact copy_apply ..

theorem fst_at (x y : Completion) : value fst •ₐ pair x y = x := by
  simp only [fst,Formal.first,value_app]
  exact Cut.OpenModel.hd_pair ..

theorem diagonal_cancel : Cancels (value fst) (value diag) :=
  (cancel_iff ..).mpr fun x => by rw [diag_at,fst_at]

theorem diagonal_fixed (x y : Completion) :
    comp (value diag) (value fst) •ₐ pair x y = pair x y ↔ x = y := by
  rw [comp_apply,fst_at,diag_at,Cut.OpenModel.pair_eq,and_iff_right rfl]

/-- The subtype is the diagonal of the product of any inhabited total type. -/
theorem diagonal_type (i : ∃ x, total x) :
    SubtypeData total (fun p => ∃ x y, total x ∧ total y ∧ p = pair x y)
      (fun p => ∃ x, p = pair x x) (value fst) (value diag) := by
  refine ⟨i,?_,?_,(fun x _ => (cancel_iff ..).mp diagonal_cancel x),?_⟩
  · rintro _ ⟨x,y,j,_,rfl⟩
    rwa [fst_at]
  · intro x j
    exact ⟨⟨x,x,j,j,diag_at _⟩,x,diag_at _⟩
  rintro _ ⟨x,y,j,_,rfl⟩ ⟨a,e⟩
  obtain ⟨rfl,rfl⟩ := Cut.OpenModel.pair_eq.mp e
  exact ⟨_,j,diag_at _⟩

/-! ## Local deductions -/

variable {f g a b : Term}

def expandTable (f : Term) : Eqn (table ▹ f) (pack (f ▹ K) (f ▹ F)) := by
  apply compute
  simp only [table,Formal.push,Formal.pointwise,Formal.first,Formal.second,pack,Audit.act,
    Audit.compose,Algebra.s_apply,Algebra.c_apply,Algebra.identity_apply]

def boolExt (yes : Eqn (f ▹ K) (g ▹ K)) (no : Eqn (f ▹ F) (g ▹ F)) :
    Eqn (table ▹ f) (table ▹ g) :=
  (expandTable f).trans (((yes.arg .pair).ap no).trans (expandTable g).symm)

def boolExample : Eqn (table ▹ constant) (table ▹ branch) := by
  apply boolExt <;> apply compute <;>
    simp only [constant,branch,pack,Audit.act,Algebra.k_apply,Algebra.pair_apply,Algebra.identity_apply]

def cancelExample : Eqn (fst ◆ diag) I := by
  apply compute
  apply Audit.open_base.ext
  intro x
  rw [Audit.compose,diag,Audit.act,Algebra.w_apply,fst,Audit.fst_at,Algebra.identity_apply]

/-- One use of cancellation under composition. -/
def projectTwice (p : Eqn (a ◆ b) I) : Eqn ((b ◆ a) ◆ (b ◆ a)) (b ◆ a) := by
  have first : Eqn ((b ◆ a) ◆ (b ◆ a)) (b ◆ (a ◆ b) ◆ a) := by
    apply compute
    apply Audit.open_base.ext
    intro x
    simp only [Audit.compose]
  refine first.trans (((Deduction.refl b).comp (p.comp (.refl a))).trans ?_)
  apply compute
  apply Audit.open_base.ext
  intro x
  simp only [Audit.compose,Algebra.identity_apply]

def boolGoal : Projection.Query := ⟨.result,table ▹ constant,table ▹ branch⟩
def cancelGoal : Projection.Query := ⟨.result,fst ◆ diag,I⟩
def rangeGoal : Projection.Query := ⟨.result,(diag ◆ fst) ◆ (diag ◆ fst),diag ◆ fst⟩

theorem replay {q : Projection.Query} (d : Eqn (q.inputs.close q.lhs) (q.inputs.close q.rhs)) :
    Arithmetic.Projects Representation.linked q :=
  ⟨Signed.lift (Representation.local_in _) d.valid.proves,
    Signed.lift (Representation.local_in _) d.proves⟩

theorem list_replay (f g : Term) : Arithmetic.Projects Representation.linked (maps f g) :=
  replay (mapComp f g)

theorem examples : Arithmetic.Projects Representation.linked boolGoal ∧
    Arithmetic.Projects Representation.linked cancelGoal ∧
    Arithmetic.Projects Representation.linked rangeGoal :=
  ⟨replay boolExample,replay cancelExample,replay (projectTwice cancelExample)⟩

end Hstar.Observation.Completion.HOL
