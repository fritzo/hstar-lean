module

import Hstar.Oracle.MembershipHull
import Hstar.Oracle.WorkModels
public import Hstar.Oracle.WorkSetTheory
import Hstar.Oracle.HenkinComplete

/-! # Exact image of the finite class calculus, even under sound extensions
-/

@[expose] public noncomputable section
namespace Hstar.Membership

private theorem inject_iterate {α : Type} (f : α → α) (x : α)
    (i : Function.Injective f) (e : ∀ y, f y ≠ x) :
    Function.Injective (Nat.rec (motive := fun _ => α) x fun _ y => f y) := by
  intro a b
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact fun _ => rfl
    | succ b => exact fun h => (e _ h.symm).elim
  | succ a ih =>
    cases b with
    | zero => exact fun h => (e _ h).elim
    | succ b => exact fun h => congrArg Nat.succ (ih (i h))

theorem ZFC.infinite {α : Type} {r : α → α → Prop} (m : ZFC r) :
    ∃ f : Nat → α, Function.Injective f := by
  obtain ⟨x,h⟩ := m.empty
  let f := fun y => (m.pair y y).choose
  have a (u y) : r u (f y) ↔ u = y := ((m.pair y y).choose_spec u).trans (iff_of_eq (or_self _))
  refine ⟨_,inject_iterate f x ?_ ?_⟩
  · intro y z i
    apply (a y z).mp
    rw [← i,a]
  intro y j
  have k := (a y y).mpr rfl
  rw [j] at k
  exact h _ k

end Hstar.Membership

namespace Hstar.Observation.Completion.Reflection.Work.Graph
open Hstar.Membership Hstar.Membership.Classes

theorem recover {p : Sentence}
    (i : ∀ e : Nat → Nat → Prop, models e relational → holds e p) :
    Nonempty (Hstar.Membership.Proof relational p) := by
  apply Henkin.complete
  intro α r j
  obtain ⟨f,k⟩ := (Classes.zfc j).infinite
  obtain ⟨e,_,a⟩ := countable_graph r (fun n => (f n).val)
    (fun _ _ w => k (Subtype.ext w))
  exact (a p).mp (i e fun q z => (a q).mpr (j q z))

theorem guarded_iff {s : Bundle} {b : Bool} (h : Certified s) (d : core b ⊆ s)
    (p : Sentence) : Proves s (target (consequence relational p)) ↔
      Nonempty (Hstar.Membership.Proof relational p) :=
  ⟨fun i => recover (valid h i),fun ⟨i⟩ => guarded d i⟩

theorem reify (b : Bool) (p : Sentence)
    (i : (target (Founded.assertion relational p)).True) :
    Proves (Founded.theory b relational) (target (Founded.assertion relational p)) := by
  let ρ : Power.Env [] := fun v => nomatch v
  have u := (Flat.Annihilator.Feedback.exactly _).mp i ρ
  obtain ⟨j⟩ := recover ((consequence_iff ρ).mp u.2)
  exact Founded.translate (b := b) (fun _ m => List.mem_append_left _ m)
    (List.mem_append_right _ (.head _)) j

/-- Additional certified clauses can shorten proofs without adding any new
closed consequences in the displayed class language. -/
theorem exact_image {s : Bundle} {b : Bool} (h : Certified s)
    (d : Founded.theory b relational ⊆ s) (p : Sentence) :
    Proves s (target (Founded.assertion relational p)) ↔
      Nonempty (Hstar.Membership.Proof relational p) := by
  constructor
  · intro i
    let ρ : Power.Env [] := fun v => nomatch v
    have u := (Flat.Annihilator.Feedback.exactly _).mp (i.sound h) ρ
    exact recover ((consequence_iff ρ).mp u.2)
  rintro ⟨i⟩
  have a : core b ⊆ s := fun _ m => d (List.mem_append_left _ m)
  have k : Founded.fact relational ∈ s := d (List.mem_append_right _ (.head _))
  exact Founded.translate a k i

theorem conservative_set_goal {s : Bundle} {b : Bool} (h : Certified s)
    (d : Founded.theory b relational ⊆ s) (p : Sentence) :
    Proves s (target (Founded.assertion relational p.restrict)) ↔ setGoal b p :=
  (exact_image h d _).trans (exact_image (setModel b) (List.Subset.refl _) _).symm

end Hstar.Observation.Completion.Reflection.Work.Graph
