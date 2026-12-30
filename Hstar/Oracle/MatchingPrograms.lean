module

public import Hstar.Oracle.Matching
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.SumPrograms

/-! # Compiling a pair of transition tests to the two matching graphs

A transition test gates a callback. Its specification only mentions
whether the result vanishes. The compiler acts correctly on arbitrary
predicate inputs, so testing a candidate needs no input projection.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Matching
open Generation Generation.Trees DataPrograms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
local notation "BOT" => embed (⊥ : Behavior)
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)
local notation "RGT" => embed (Algebra.denote Term.inr)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

variable {α β : Type} (X : DataPrograms α) (Y : DataPrograms β)

def Edge (R : α → α → Prop) (r : Completion) :=
  ∀ x u p, app (app (app r (X.point x)) (X.point u)) p = BOT ↔ (R x u → p = BOT)

def rules := ((X.prod X).prod Y).sum ((Y.prod Y).prod X)

def swapArg := Orbit.shift (concrete.push tl hd)

theorem swap_at (p x y : Completion) :
    app (app swapArg p) (pair x y) = app p (pair y x) := by
  rw [swapArg,Orbit.shift_at,push_at,tl_pair,hd_pair]

def both (a b : Completion) := app (app S (comp dispatch a)) (comp b swapArg)

theorem both_left (a b p w : Completion) :
    app (app (both a b) p) (app leaf w) = app (app a p) w := by
  rw [both,subs_apply,comp_apply,dispatch_at,cases_leaf]

theorem both_right (a b p w : Completion) :
    app (app (both a b) p) (app RGT w) = app (app b (app swapArg p)) w := by
  rw [both,subs_apply,comp_apply,comp_apply,dispatch_at,cases_right]

def start (r : Completion) :=
  comp (app S (app (app S (comp r (comp hd hd))) (comp tl hd)))
    (Orbit.shift (concrete.push (comp hd hd) tl))

def reply (e t : Completion) :=
  comp (app B e) (comp (app S (comp S (comp t tl)))
    (comp (Orbit.shift (comp tl hd)) Horn.curryConsumer))

theorem start_at (r p x u y : Completion) :
    app (app (start r) p) (pair (pair x u) y) =
      app (app (app r x) u) (app p (pair x y)) := by
  simp only [start,comp_apply,subs_apply,Orbit.shift_at,push_at,hd_pair,tl_pair]

theorem reply_at (e t p x u y : Completion) :
    app (app (reply e t) p) (pair (pair x u) y) =
      app e (app (app S (app t y)) (app (app Horn.curryConsumer p) u)) := by
  simp only [reply,comp_apply]
  change app (comp e _) _ = _
  simp only [comp_apply,subs_apply,Orbit.shift_at,tl_pair,hd_pair]

def conclusions (r t : Completion) := both (start r) (start t)
def premises (r t : Completion) := both (reply Y.enum t) (reply X.enum r)

variable {X Y} {R : α → α → Prop} {T : β → β → Prop} {r t : Completion}

theorem Edge.reply_zero (ht : Edge Y T t) (p x u : Completion) (y : β) :
    app (app (reply Y.enum t) p) (pair (pair x u) (Y.point y)) = BOT ↔
      ∀ v, T y v → app p (pair u (Y.point v)) = BOT := by
  rw [reply_at,Y.enumerate]
  have z {f : β → Completion} : (⨆ i, f i) = BOT ↔ ∀ i, f i = BOT :=
    ⟨fun h i => le_antisymm ((le_iSup f i).trans_eq h) (embed_bot_le _),
      fun h => le_antisymm (iSup_le fun i => (h i).le) (embed_bot_le _)⟩
  simp only [z,subs_apply,Horn.curry_at]
  exact forall_congr' fun v => ht y v _

def Reads (A : DataPrograms α) (D : DataPrograms β) (a : Completion) (F : α → β → Prop) :=
  ∀ p i, app (app a p) (A.point i) = BOT ↔ ∀ j, F i j → app p (D.point j) = BOT

theorem Reads.box {a : Completion} {F : α → β → Prop} (h : Reads X Y a F) :
    X.space.Box Y.space a F := by
  intro U i
  change app (app a (Y.space.name U)) (X.point i) = BOT ↔ _
  rw [h]
  exact forall_congr' fun j => imp_congr_right fun _ =>
    Set.ext_iff.mp (Y.space.read_name U) j

variable (hr : Edge X R r) (ht : Edge Y T t)
include hr ht

theorem conclusions_read :
    Reads (rules X Y) (X.prod Y) (conclusions r t) (conclude R T) := by
  rintro p (⟨⟨x,u⟩,y⟩|⟨⟨y,v⟩,x⟩)
  · change app (app (both _ _) p) (app leaf (pair (pair (X.point x) (X.point u)) (Y.point y))) =
      BOT ↔ _
    rw [both_left,start_at,hr]
    exact ⟨by rintro h _ ⟨e,rfl⟩; exact h e,fun h e => h (x,y) ⟨e,rfl⟩⟩
  change app (app (both _ _) p) (app RGT (pair (pair (Y.point y) (Y.point v)) (X.point x))) =
    BOT ↔ _
  rw [both_right,start_at,ht,swap_at]
  exact ⟨by rintro h _ ⟨e,rfl⟩; exact h e,fun h e => h (x,y) ⟨e,rfl⟩⟩

theorem premises_read :
    Reads (rules X Y) (X.prod Y) (premises X Y r t) (require R T) := by
  rintro p (⟨⟨x,u⟩,y⟩|⟨⟨y,v⟩,x⟩)
  · change app (app (both _ _) p) (app leaf (pair (pair (X.point x) (X.point u)) (Y.point y))) =
      BOT ↔ _
    rw [both_left,ht.reply_zero]
    exact ⟨by rintro h ⟨i,j⟩ ⟨rfl,e⟩; exact h j e,fun h v e => h (u,v) ⟨rfl,e⟩⟩
  change app (app (both _ _) p) (app RGT (pair (pair (Y.point y) (Y.point v)) (X.point x))) =
    BOT ↔ _
  rw [both_right,hr.reply_zero]
  simp only [swap_at]
  exact ⟨by rintro h ⟨i,j⟩ ⟨rfl,e⟩; exact h i e,fun h u e => h (u,v) ⟨rfl,e⟩⟩

end Hstar.Observation.Completion.Matching
