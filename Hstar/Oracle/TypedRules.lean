module

public import Hstar.Oracle.PredicateSpace

/-! # Rules, goals and dual invariants over different data types

A rule index can carry a different type from the goals it connects.
The same inequality checks closure on the zero set and checks a
coinductive simulation on its complement.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.PredicateSpace
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

variable {α β γ : Type}
variable {X : PredicateSpace α} {Y : PredicateSpace β} {Z : PredicateSpace γ}
variable {f g : Completion} {R : α → β → Prop} {S : β → γ → Prop}

def Box (X : PredicateSpace α) (Y : PredicateSpace β) (f : Completion) (R : α → β → Prop) :=
  ∀ U i, i ∈ X.op Y f U ↔ ∀ j, R i j → j ∈ U

theorem Box.order {T : α → β → Prop} (h : X.Box Y f R) (k : X.Box Y g T) :
    X.projection.norm Y.projection f ≤ X.projection.norm Y.projection g ↔
      ∀ i j, R i j → T i j := by
  rw [norm_order]
  constructor
  · intro sub i j e
    have hi : i ∈ X.op Y g {j | T i j} := (k _ _).mpr fun _ => id
    exact (h _ _).mp (sub _ hi) _ e
  exact fun le U i hi => (h _ _).mpr fun j e => (k _ _).mp hi j (le i j e)

theorem Box.through (h : X.Box Y f R) (k : Y.Box Z g S) :
    X.Box Z (Y.projection.through f g) (fun i l => ∃ j, R i j ∧ S j l) := by
  intro U i
  rw [op_through]
  change i ∈ X.op Y f (Y.op Z g U) ↔ _
  rw [h]
  exact ⟨by rintro e l ⟨j,a,b⟩; exact (k _ _).mp (e _ a) _ b,
    fun e j a => (k _ _).mpr fun l b => e l ⟨j,a,b⟩⟩

theorem Box.join {T : α → β → Prop} (h : X.Box Y f R) (k : X.Box Y g T) :
    X.Box Y (f ⊔ g) (fun i j => R i j ∨ T i j) := by
  intro U i
  rw [op_join,Set.mem_inter_iff,h,k]
  exact ⟨fun ⟨a,b⟩ j e => e.elim (a j) (b j),
    fun e => ⟨fun j a => e j (.inl a),fun j b => e j (.inr b)⟩⟩

theorem box_identity (X : PredicateSpace α) : X.Box X I Eq := by
  intro U i
  rw [op_identity]
  exact ⟨fun a _ e => e ▸ a,fun a => a _ rfl⟩

/-- Relations in the second argument list the conclusions of each rule. -/
def infer (X : PredicateSpace α) (Y : PredicateSpace β)
    (a : Completion) (B : β → α → Prop) : Set α →o Set α :=
  ⟨fun U => {j | ∃ i, i ∈ Y.op X a U ∧ B i j},by
    rintro _ _ h _ ⟨i,hi,e⟩
    exact ⟨i,(Y.op X a).monotone h hi,e⟩⟩

variable {a b : Completion} {A B : β → α → Prop}

theorem Box.infer_at (ha : Y.Box X a A) (B : β → α → Prop) (U : Set α) (x : α) :
    x ∈ X.infer Y a B U ↔ ∃ i, B i x ∧ ∀ j, A i j → j ∈ U :=
  exists_congr fun _ => and_comm.trans (and_congr_right fun _ => ha _ _)

theorem Box.adjunction (hb : Y.Box X b B) (a : Completion) (U : Set α) :
    Y.op X a U ⊆ Y.op X b U ↔ X.infer Y a B U ⊆ U := by
  constructor
  · rintro h _ ⟨i,hi,e⟩
    exact (hb _ _).mp (h hi) _ e
  exact fun h i hi => (hb _ _).mpr fun j e => h ⟨i,hi,e⟩

theorem Box.closed (hb : Y.Box X b B) (a p : Completion) :
    X.projection.Closed Y.projection a b p ↔ X.infer Y a B (X.extent p) ⊆ X.extent p :=
  (X.closed_iff Y _ _ _).trans (hb.adjunction a _)

theorem Box.generates (hb : Y.Box X b B) (a p : Completion) :
    X.projection.Generates Y.projection a b p ↔ X.extent p ⊆ (X.infer Y a B).lfp := by
  rw [generates_iff]
  exact ⟨fun h => h _ ((hb.adjunction a _).mpr (X.infer Y a B).map_lfp.le),
    fun h U sub => h.trans ((X.infer Y a B).lfp_le ((hb.adjunction a U).mp sub))⟩

def support (X : PredicateSpace α) (p : Completion) : Set α := (X.extent p)ᶜ

/-- Every way of concluding a supported goal has a supported premise. -/
def Defends (A B : β → α → Prop) (U : Set α) :=
  ∀ x ∈ U, ∀ i, B i x → ∃ j, A i j ∧ j ∈ U

theorem dual_closed (ha : Y.Box X a A) (hb : Y.Box X b B) (p : Completion) :
    X.projection.Closed Y.projection a b p ↔ Defends A B (X.support p) := by
  rw [hb.closed]
  constructor
  · intro cl x hx i e
    by_contra bad
    apply hx
    apply cl
    exact (ha.infer_at _ _ _).mpr ⟨i,e,fun j hj => by
      by_contra no
      exact bad ⟨j,hj,no⟩⟩
  intro h x hx
  obtain ⟨i,e,ok⟩ := (ha.infer_at _ _ _).mp hx
  by_contra no
  obtain ⟨j,hj,nj⟩ := h x no i e
  exact nj (ok j hj)

theorem defended_iff (ha : Y.Box X a A) (hb : Y.Box X b B) (x : α) :
    (∃ U, Defends A B U ∧ x ∈ U) ↔ x ∉ (X.infer Y a B).lfp := by
  constructor
  · rintro ⟨U,h,hx⟩ bad
    have e : X.support (X.name Uᶜ) = U := by rw [support,read_name,compl_compl]
    rw [← e] at h hx
    exact hx ((X.infer Y a B).lfp_le ((hb.closed a _).mp
      ((dual_closed ha hb _).mpr h)) bad)
  intro h
  let F := X.infer Y a B
  refine ⟨X.support (X.name F.lfp),(dual_closed ha hb _).mp ?_,?_⟩
  · rw [hb.closed,read_name]
    exact F.map_lfp.le
  rw [support,read_name]
  exact h

end Hstar.Observation.Completion.PredicateSpace
