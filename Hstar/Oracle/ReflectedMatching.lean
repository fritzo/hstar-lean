module

public import Hstar.Oracle.SupportReflection
public import Hstar.Oracle.GuardedMatching

/-! # Retaining the greatest bisimulation

The completed least fixed point supplies the external witness.
Retaining a rank-one witness then suffices for one predicate recognizing
all bisimilar pairs, even when the input presentations lack equality
tests in the selected collection.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Matching
open Reflection DataPrograms PredicateSpace

local notation "BOT" => embed (⊥ : Behavior)

variable {α β : Type} {X : DataPrograms α} {Y : DataPrograms β}
variable {M : Completion → Prop} {a b : Completion} {A D : β → α → Prop}

theorem maximum_exists (ha : Reads Y X a A) (hb : Reads Y X b D) :
    ∃ p, MaxSupport X (left Y.enum b) (right Y.enum a) p := by
  let F := X.space.infer Y.space a D
  refine ⟨X.space.name F.lfp,(erase ha hb _).mp ?_,?_⟩
  · rw [hb.box.closed,read_name]
    exact F.map_lfp.le
  intro q h i hi bad
  change i ∈ X.space.extent (X.space.name F.lfp) at bad
  rw [read_name] at bad
  exact hi (F.lfp_le ((hb.box.closed _ _).mp ((erase ha hb _).mpr h)) bad)

theorem reflected_generated (ha : Reads Y X a A) (hb : Reads Y X b D)
    (m : ClosedPrograms M) (r : ReflectsAt M 1)
    (mx : M X.enum) (my : M Y.enum) (ma : M a) (mb : M b) :
    ∃ p, M p ∧ X.space.extent p = (X.space.infer Y.space a D).lfp := by
  have g : M (Generation.guard Y.enum) := m.ap (m.finite _) my
  obtain ⟨p,mp,hp,least⟩ := reflected_maximum m r mx (m.compose g mb)
    (m.compose g (m.compose (m.ap (m.finite _) (m.finite _)) ma)) (maximum_exists ha hb)
  let F := X.space.infer Y.space a D
  have k : X.space.projection.Closed Y.space.projection a b (X.space.name F.lfp) := by
    rw [hb.box.closed,read_name]
    exact F.map_lfp.le
  refine ⟨p,mp,Set.Subset.antisymm ?_ (F.lfp_le
    ((hb.box.closed _ _).mp ((erase ha hb _).mpr hp)))⟩
  intro i hi
  by_contra bad
  apply least _ ((erase ha hb _).mp k) _ hi
  rw [support,read_name]
  exact bad

variable {r t : Completion} {R : α → α → Prop} {T : β → β → Prop}

theorem rules_mem (m : ClosedPrograms M) (mx : M X.enum) (my : M Y.enum) :
    M (rules X Y).enum :=
  m.join (m.compose (pairEnum_mem m (pairEnum_mem m mx mx) my) (m.shift (m.finite _)))
    (m.compose (pairEnum_mem m (pairEnum_mem m my my) mx) (m.shift (m.finite _)))

theorem both_mem (m : ClosedPrograms M) (ma : M a) (mb : M b) :
    M (both a b) :=
  m.ap (m.ap (m.finite _) (m.compose (m.finite _) ma)) (m.compose mb (m.shift (m.push m.tl m.hd)))

theorem start_mem (m : ClosedPrograms M) (mr : M r) : M (start r) :=
  m.compose (m.ap (m.finite _) (m.ap (m.ap (m.finite _) (m.compose mr (m.compose m.hd m.hd)))
    (m.compose m.tl m.hd))) (m.shift (m.push (m.compose m.hd m.hd) m.tl))

theorem reply_mem (m : ClosedPrograms M) (me : M a) (mt : M t) : M (reply a t) :=
  m.compose (m.ap (m.finite _) me) (m.compose
    (m.ap (m.finite _) (m.compose (m.finite _) (m.compose mt m.tl)))
    (m.compose (m.shift (m.compose m.tl m.hd)) (curry_mem m)))

variable (hr : Edge X R r) (ht : Edge Y T t)
variable (m : ClosedPrograms M) (mx : M X.enum) (my : M Y.enum) (mr : M r) (mt : M t)
include hr ht m mx my mr mt

theorem reflected_similar (ref : ReflectsAt M 1) :
    ∃ p, M p ∧ ∀ x y, app p (pair (X.point x) (Y.point y)) ≠ BOT ↔ Similar R T x y := by
  obtain ⟨p,mp,hp⟩ := reflected_generated (premises_read hr ht) (conclusions_read hr ht)
    m ref (pairEnum_mem m mx my) (rules_mem m mx my)
    (both_mem m (reply_mem m my mt) (reply_mem m mx mr))
    (both_mem m (start_mem m mr) (start_mem m mt))
  refine ⟨p,mp,fun x y => ?_⟩
  change (x,y) ∉ (X.prod Y).space.extent p ↔ _
  rw [hp,← distinguishable (premises_read hr ht).box (conclusions_read hr ht).box,not_not]

theorem reflected_pair (ref : ReflectsAt M 0) {x : α} {y : β}
    (hx : M (X.point x)) (hy : M (Y.point y)) (h : Similar R T x y) :
    ∃ p, M p ∧ IsBisim R T ((X.prod Y).space.support p) ∧
      app p (pair (X.point x) (Y.point y)) ≠ BOT := by
  have g : M (Generation.guard (rules X Y).enum) := m.ap (m.finite _) (rules_mem m mx my)
  have l : M (lhs X Y r t) := m.compose g (both_mem m (start_mem m mr) (start_mem m mt))
  have k : M (rhs X Y r t) := m.compose g (m.compose (m.ap (m.finite _) (m.finite _))
    (both_mem m (reply_mem m my mt) (reply_mem m mx mr)))
  obtain ⟨p,mp,hp,e⟩ := reflected_point m ref l k (m.pairing hx hy) ((witness hr ht x y).mp h)
  exact ⟨p,mp,(check hr ht _).mp hp,e⟩

end Hstar.Observation.Completion.Matching
