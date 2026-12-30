module

public import Hstar.Oracle.TypedRules
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.GuardedGeneration

/-! # Bisimulation as one program inequality

A challenge chooses a side and a proposed edge. Its conclusion is the
starting position if the edge exists. Its premises are precisely the
positions reachable by a matching reply.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Matching
open PredicateSpace Reflection Generation
local notation "BOT" => embed (⊥ : Behavior)

variable {α β : Type} (R : α → α → Prop) (T : β → β → Prop)

def IsBisim (U : Set (α × β)) :=
  ∀ x y, (x,y) ∈ U →
    (∀ u, R x u → ∃ v, T y v ∧ (u,v) ∈ U) ∧
    (∀ v, T y v → ∃ u, R x u ∧ (u,v) ∈ U)

def Similar (x : α) (y : β) := ∃ U, IsBisim R T U ∧ (x,y) ∈ U

abbrev Challenge (α β : Type) := ((α × α) × β) ⊕ ((β × β) × α)

def conclude : Challenge α β → α × β → Prop
  | .inl ((x,u),y), z => R x u ∧ z = (x,y)
  | .inr ((y,v),x), z => T y v ∧ z = (x,y)

def require : Challenge α β → α × β → Prop
  | .inl ((_,u),y), z => u = z.1 ∧ T y z.2
  | .inr ((_,v),x), z => v = z.2 ∧ R x z.1

theorem defended (U : Set (α × β)) :
    Defends (require R T) (conclude R T) U ↔ IsBisim R T U := by
  constructor
  · intro h x y hx
    constructor
    · intro u e
      obtain ⟨⟨i,j⟩,⟨rfl,t⟩,m⟩ := h _ hx (.inl ((x,u),y)) ⟨e,rfl⟩
      exact ⟨j,t,m⟩
    intro v e
    obtain ⟨⟨i,j⟩,⟨rfl,t⟩,m⟩ := h _ hx (.inr ((y,v),x)) ⟨e,rfl⟩
    exact ⟨i,t,m⟩
  rintro h z hz (⟨⟨x,u⟩,y⟩|⟨⟨y,v⟩,x⟩) ⟨e,rfl⟩
  · obtain ⟨v,t,m⟩ := (h _ _ hz).1 _ e
    exact ⟨(u,v),⟨rfl,t⟩,m⟩
  obtain ⟨u,t,m⟩ := (h _ _ hz).2 _ e
  exact ⟨(u,v),⟨rfl,t⟩,m⟩

variable {R T} {X : PredicateSpace (α × β)} {Y : PredicateSpace (Challenge α β)}
variable {a b : Completion}
variable (ha : Y.Box X a (require R T)) (hb : Y.Box X b (conclude R T))
include ha hb

theorem comparison (p : Completion) :
    X.projection.Closed Y.projection a b p ↔ IsBisim R T (X.support p) :=
  (dual_closed ha hb p).trans (defended R T _)

theorem similar_iff (x : α) (y : β) :
    Similar R T x y ↔
      ∃ p, X.projection.Closed Y.projection a b p ∧ app p (X.point (x,y)) ≠ BOT := by
  constructor
  · rintro ⟨U,h,m⟩
    have e : X.support (X.name Uᶜ) = U := by rw [support,read_name,compl_compl]
    rw [← e] at h m
    exact ⟨_,(comparison ha hb _).mpr h,m⟩
  rintro ⟨p,h,m⟩
  exact ⟨_,(comparison ha hb p).mp h,m⟩

theorem distinguishable (x : α) (y : β) :
    ¬ Similar R T x y ↔ (x,y) ∈ (X.infer Y a (conclude R T)).lfp := by
  simp only [Similar,← defended,defended_iff ha hb,not_not]

theorem exclusion (x : α) (y : β) :
    ¬ Similar R T x y ↔
      NoRoot (counterexample (Y.projection.norm X.projection b)
        (Y.projection.norm X.projection a) (app box (X.point (x,y))) BOT) := by
  rw [similar_iff ha hb,← entails_iff]
  simp only [not_exists,not_and,not_not,Entails,box_at,bot_apply,Projection.Closed]
  exact forall_congr' fun p => imp_congr_right fun _ =>
    ⟨Eq.le,fun h => le_antisymm h (embed_bot_le _)⟩

end Hstar.Observation.Completion.Matching
