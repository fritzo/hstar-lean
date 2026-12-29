module

public import Hstar.Diffusion.LeafEdit
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.RuleInduction

/-! # Finite existential projection in the conclusion graph

Precomposition on tests acts as direct image on conclusions. In particular
the first projection implements existential quantification. Even a constant
map yields an operator that cannot be represented by a single box.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open PartrecCompiler (num leftC left_num)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

theorem box_shift {r : Completion} {u : ℕ → ℕ}
    (h : ∀ i, app r (embed (num i)) = embed (num (u i))) :
    Box (Orbit.shift r) (fun i j => u i = j) := by
  intro X i
  change app (app (Orbit.shift r) (reprSet X)) (embed (num i)) = BOT ↔ _
  rw [Orbit.shift_at, h]
  change u i ∈ extent (reprSet X) ↔ _
  rw [extent_repr]
  exact ⟨fun e _ eq => eq ▸ e,fun e => e _ rfl⟩

theorem infer_image (a : Completion) (u : ℕ → ℕ) (X : Set ℕ) :
    infer a (fun i j => u i = j) X = u '' (operator a X) := rfl

theorem box_left : Box (Orbit.shift (embed leftC)) (fun i j => i.unpair.1 = j) :=
  box_shift fun i => by rw [app_embed,left_num]

theorem infer_left (a : Completion) (X : Set ℕ) (j : ℕ) :
    j ∈ infer a (fun i j => i.unpair.1 = j) X ↔ ∃ k, Nat.pair j k ∈ operator a X := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.unpair.2,by rwa [Nat.pair_unpair]⟩
  rintro ⟨k,hk⟩
  exact ⟨_,hk,by simp only [Nat.unpair_pair]⟩

/-- Three applications over the named composition, exchange and constant basis. -/
def collapseTerm : Term := .app (.app .c .b) (.app .k .k)

theorem collapse_exact : embed (Algebra.denote collapseTerm) = Orbit.shift (app K K) := by
  simp only [Orbit.shift, app_embed]
  rfl

/-- A direct spelling sharing the constant function returning the seed. -/
def compactCollapse : Term :=
  let c := Term.app .k .k
  .app (.app .s c) (.app (.app .s .identity) c)

theorem collapse_cost :
    collapseTerm.appCount = 123 ∧ compactCollapse.appCount = 8 ∧ Term.identity.appCount = 2 :=
  ⟨rfl,rfl,rfl⟩

theorem compactCollapse_exact :
    embed (Algebra.denote compactCollapse) = embed (Algebra.denote collapseTerm) := by
  let s := embed (Algebra.denote Term.s)
  have eq : embed (Algebra.denote compactCollapse) =
      app (app s (app K K)) (app (app s I) (app K K)) := by
    unfold s
    simp only [app_embed]
    rfl
  rw [eq, collapse_exact]
  apply ext_app
  intro p
  apply ext_app
  intro x
  unfold s
  rw [subs_apply, k_apply, subs_apply, identity_apply, k_apply, k_apply, Orbit.shift_at,
    k_apply]

theorem collapse_box : Box (embed (Algebra.denote collapseTerm)) (fun _ j => 0 = j) := by
  rw [collapse_exact]
  exact box_shift (u := fun _ => 0) fun _ => k_apply _ _

theorem collapse_at (X : Set ℕ) (j : ℕ) :
    j ∈ infer I (fun _ j => 0 = j) X ↔ X.Nonempty ∧ 0 = j := by
  have id : operator I X = X := by
    change extent (app I (reprSet X)) = _
    rw [identity_apply, extent_repr]
  change (∃ i, i ∈ operator I X ∧ 0 = j) ↔ _
  rw [id]
  exact ⟨by rintro ⟨i,h,e⟩; exact ⟨⟨i,h⟩,e⟩, by rintro ⟨⟨i,h⟩,e⟩; exact ⟨i,h,e⟩⟩

theorem collapse_not_operator :
    ¬ ∃ f, operator f = infer I (fun _ j => 0 = j) := by
  rintro ⟨f,h⟩
  let X : Bool → Set ℕ := fun b => if b then {0} else {1}
  have allX : 0 ∈ operator f (⋂ b, X b) := by
    rw [operator_inter]
    refine Set.mem_iInter.mpr fun b => ?_
    rw [h,collapse_at]
    exact ⟨by cases b <;> simp [X],rfl⟩
  rw [h,collapse_at] at allX
  obtain ⟨i,hi⟩ := allX.1
  have ha := Set.mem_iInter.mp hi true
  have hb := Set.mem_iInter.mp hi false
  simp [X] at ha hb
  omega

end Hstar.Observation.Completion.Kernel
