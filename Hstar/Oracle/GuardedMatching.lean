module

public import Hstar.Oracle.MatchingPrograms
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedOrder

/-! # Eliminating both projections from matching

A raw graph program reads only the zero set of its argument. For two
such graphs it suffices to guard the output comparison by the rule
enumerator. No equality test occurs in the resulting comparison.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Matching
open Generation Reflection
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div
local notation "B" => embed (Algebra.denote Term.b)

variable {α β : Type} {X : DataPrograms α} {Y : DataPrograms β}
variable {a b : Completion} {A D : β → α → Prop}

def left (e b : Completion) := comp (guard e) b
def right (e a : Completion) := comp (guard e) (comp (app B DIV) a)

theorem Reads.extent (ha : Reads Y X a A) (p : Completion) :
    Y.space.op X.space a (X.space.extent p) = Y.space.extent (app a p) := by
  ext i
  rw [ha.box]
  exact (ha p i).symm

theorem erase (ha : Reads Y X a A) (hb : Reads Y X b D) (p : Completion) :
    X.space.projection.Closed Y.space.projection a b p ↔
      app (left Y.enum b) p ≤ app (right Y.enum a) p := by
  rw [PredicateSpace.closed_iff,ha.extent,hb.extent,left,right,comp_apply,comp_apply,comp_apply]
  change _ ↔ app (guard Y.enum) _ ≤ app (guard Y.enum) (comp DIV (app a p))
  rw [guard_exact Y.enumerates Y.selectable]
  simp only [comp_apply,Kernel.implies]
  exact ⟨by rintro sub _ ⟨i,rfl⟩; exact @sub i,fun h i => h _ ⟨i,rfl⟩⟩

variable {R : α → α → Prop} {T : β → β → Prop} {r t : Completion}

def lhs (X : DataPrograms α) (Y : DataPrograms β) (r t : Completion) :=
  left (rules X Y).enum (conclusions r t)

def rhs (X : DataPrograms α) (Y : DataPrograms β) (r t : Completion) :=
  right (rules X Y).enum (premises X Y r t)

variable (hr : Edge X R r) (ht : Edge Y T t)
include hr ht

theorem check (p : Completion) :
    app (lhs X Y r t) p ≤ app (rhs X Y r t) p ↔
      IsBisim R T ((X.prod Y).space.support p) :=
  (erase (premises_read hr ht) (conclusions_read hr ht) p).symm.trans
    (comparison (premises_read hr ht).box (conclusions_read hr ht).box p)

theorem witness (x : α) (y : β) :
    Similar R T x y ↔ ∃ p, app (lhs X Y r t) p ≤ app (rhs X Y r t) p ∧
      app p (pair (X.point x) (Y.point y)) ≠ BOT := by
  rw [similar_iff (premises_read hr ht).box (conclusions_read hr ht).box]
  exact exists_congr fun p => and_congr_left fun _ =>
    erase (premises_read hr ht) (conclusions_read hr ht) p

theorem noRoot (x : α) (y : β) :
    ¬ Similar R T x y ↔ NoRoot (counterexample (lhs X Y r t) (rhs X Y r t)
      (app box (pair (X.point x) (Y.point y))) BOT) := by
  rw [witness hr ht,← entails_iff]
  simp only [not_exists,not_and,not_not,Entails,box_at,bot_apply]
  exact forall_congr' fun p => imp_congr_right fun _ =>
    ⟨Eq.le,fun h => le_antisymm h (embed_bot_le _)⟩

end Hstar.Observation.Completion.Matching
