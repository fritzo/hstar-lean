module

public import Hstar.Oracle.LocalJoinTests
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.Envelope

/-! # The local comparison formula expresses exposure at a single point
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Shallow
namespace LocalJoin
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open DataTerms (value)
open Semantic (neg imp form_imp holds_imp)
local infixl:70 " ◁ " => app
local notation "H" => concrete.hd
local notation "T" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)
local notation "M" => concrete.atom
local notation "R" => concrete.all
local infixr:60 " ◆ " => concrete.dot

def dropName := concrete.lift T
def dropThree := concrete.lift (T ◆ T ◆ T)
def allY (q : Completion) := allQ (imp (q ◆ dropThree) check)
def exposed (q : Completion) :=
  allQ (imp key (imp (allY q) ((q ◆ dropName) ◆ T)))
def row (m q : Completion) :=
  concrete.push (imp (q ◆ dropName) m) (imp m (exposed q))

theorem name_at (x p e : Completion) : dropName ◁ (pair x (pair p e)) = pair x e := by
  rw [dropName,Basis.lift,push_at,hd_pair]
  change pair x (Completion.comp _ _ ◁ _) = _
  rw [comp_apply,tl_pair,tl_pair]

theorem three_at (y z x p e : Completion) :
    dropThree ◁ (pair y (pair z (pair x (pair p e)))) = pair y e := by
  rw [dropThree,Basis.lift,push_at,hd_pair]
  change pair y (Completion.comp (Completion.comp _ (Completion.comp _ _)) _ ◁ _) = _
  rw [comp_apply,tl_pair,comp_apply,comp_apply,tl_pair,tl_pair,tl_pair]

variable {m q : Completion}
theorem key_form : Form key := Form.atom _ _
theorem check_form : Form check := Form.atom _ _
variable (hq : Form q)
include hq

theorem allY_form : Form (allY q) := form_univ (form_imp (hq.pull _) check_form)

theorem allY_at (z x p e : Completion) :
    Holds (allY q) (pair z (pair x (pair p e))) ↔
      ∀ y, Holds q (pair y e) → ∀ f,
        y ◁ (H ◁ z) ◁ (T ◁ z) ◁ (f ◁ y) ◁ (f ◁ x) = f ◁ x := by
  rw [allY,holds_univ (form_imp (hq.pull _) check_form)]
  apply forall_congr'
  intro y
  rw [holds_imp (hq.pull _) check_form,holds_dot,three_at,check_at]

theorem exposed_form : Form (exposed q) :=
  form_univ (form_imp key_form (form_imp (allY_form hq) ((hq.pull _).pull _)))

theorem exposed_at (x p e : Completion) :
    Holds (exposed q) (pair x (pair p e)) ↔
      ∀ a b, Envelope.Exposes (fun y => Holds q (pair y e)) x a b → Holds q (pair x e) := by
  have t := form_imp (allY_form hq) ((hq.pull dropName).pull T)
  rw [exposed,holds_univ (form_imp key_form t)]
  simp only [holds_imp key_form t,holds_imp (allY_form hq) ((hq.pull dropName).pull T),
    holds_dot,tl_pair,name_at,key_at,allY_at hq]
  constructor
  · intro i a b j
    have z := i (pair a b)
    rw [hd_pair,tl_pair] at z
    exact z j.1 j.2
  exact fun h _ i j => h _ _ ⟨i,j⟩

theorem row_form (hm : Form m) : Form (row m q) :=
  (form_imp (hq.pull _) hm).push (form_imp hm (exposed_form hq))

theorem row_at (hm : Form m) (p e : Completion)
    (i : ∀ x, Holds m (pair x (pair p e)) ↔ x ≤ p) :
    Holds (allQ (row m q)) (pair p e) ↔ Envelope.Names (fun y => Holds q (pair y e)) p := by
  rw [holds_univ (row_form hq hm)]
  apply forall_congr'
  intro x
  rw [row,holds_push,holds_imp (hq.pull _) hm,holds_imp hm (exposed_form hq),
    holds_dot,name_at,exposed_at hq,i]
end LocalJoin

end Flat

end Hstar.Observation.Completion.Reflection
