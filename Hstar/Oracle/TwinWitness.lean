module

public import Hstar.Oracle.TwinValidity
public import Hstar.Oracle.AnnihilatorModel
import Hstar.Oracle.FlatRelated

/-! # Annihilators survive direct products, even for nonrectangular predicates
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Twin
open Flat.Semantic (imp both)
open Flat.Annihilator (row name tests skip)
open Flat.LocalJoin (allQ)
open Shallow.Basis (concrete)
local notation "BOT" => embed (⊥ : Behavior)
def bottom : Two := fun _ => BOT

def coordinate (P : Two → Prop) (i : Bool) (x : Completion) := ∃ e, P e ∧ e i = x
def hull (P : Two → Prop) : Two := fun i => Polar.hull (coordinate P i)

theorem annihilates (P : Two → Prop) (f : Two) :
    call (hull P) f = bottom ↔ ∀ x, P x → call f x = bottom := by
  constructor
  · intro e x h
    funext i
    exact (Polar.zero _ _).mp (congrFun e i) _ ⟨x,h,rfl⟩
  intro d
  funext i
  apply (Polar.zero _ _).mpr
  rintro _ ⟨x,h,rfl⟩
  exact congrFun (d x h) i

variable {p q : Completion}
theorem form_imp (i : Form p) (j : Form q) : Form (imp p q) :=
  (i.push j.neg).neg

theorem holds_imp (i : Form p) (j : Form q) (e : Two) :
    Holds (imp p q) e ↔ (Holds p e → Holds q e) := by
  rw [imp,holds_neg (i.push j.neg),holds_push,holds_neg j,not_and,not_not]

theorem form_both (i : Form p) (j : Form q) : Form (Flat.Semantic.both p q) :=
  (form_imp i j).push (form_imp j i)

theorem holds_both (i : Form p) (j : Form q) (e : Two) :
    Holds (Flat.Semantic.both p q) e ↔ (Holds p e ↔ Holds q e) := by
  rw [Flat.Semantic.both,holds_push,holds_imp i j,holds_imp j i,← iff_iff_implies_and_implies]

theorem form_univ (h : Form q) : Form (allQ q) := h.neg.all

theorem holds_univ (h : Form q) (e : Two) :
    Holds (allQ q) e ↔ ∀ x, Holds q (mk x e) := by
  rw [allQ,holds_all h.neg.all]
  simp only [holds_neg h,not_not]

theorem drop_at (y f p e : Two) : act skip (mk y (mk f (mk p e))) = mk y e :=
  funext fun _ => Flat.Annihilator.drop_at _ _ _ _

theorem row_at (y f e : Two) : Holds row (mk y (mk f e)) ↔ call f y = bottom := by
  unfold row Flat.Double.zero
  rw [holds_atom,funext_iff]
  conv_rhs => rw [funext_iff]
  apply forall_congr'
  intro i
  exact ((Flat.holds_atom _ _ _).symm.trans (Flat.Annihilator.row_at (y i) (f i) (e i)))

theorem row_form : Form row := Form.atom _ _

variable (hq : Form q)
include hq in
theorem tests_form : Form (tests q) := form_univ (form_imp (hq.pull _) row_form)

include hq in
theorem name_at (p e : Two) :
    Holds (name q) (mk p e) ↔
      ∀ f, call p f = bottom ↔ ∀ x, Holds q (mk x e) → call f x = bottom := by
  rw [name,holds_univ (form_both row_form (tests_form hq))]
  apply forall_congr'
  intro f
  rw [holds_both row_form (tests_form hq),row_at,tests,holds_univ (form_imp (hq.pull _) row_form)]
  simp only [holds_imp (hq.pull _) row_form,holds_dot,drop_at,row_at]

variable {a : Reflection.Finite.Alphabet} (h : a.OrbitValid)

theorem sets : Flat.Annihilator.Sets a (valid h) := by
  intro q i
  rw [valid,Flat.evaluate_all,Flat.Annihilator.evaluate_formula,Flat.eval_failure]
  have f := form_univ (form_both row_form (tests_form i.1))
  refine ⟨f.all,Form.atom _ _,fun e k => ?_⟩
  let P := fun x => Holds (LocalData.evaluate h q) (mk x e)
  have j := (name_at i.1 (hull P) e).mpr (annihilates P)
  exact ((holds_all f.all e).mp k _ j).elim

end Twin

end Hstar.Observation.Completion.Reflection
