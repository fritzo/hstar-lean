module

public import Hstar.Oracle.InductionAlgebra
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Directed graphs as normalized programs

Every program preserving the full set represents a unique graph. The
normalized program order is exactly edge inclusion. Arbitrary programs
also preserve nonempty intersections on the represented sets.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

theorem step_at (f p : Completion) : app (step f) p = reprSet (operator f (extent p)) := by
  rw [step, comp_apply, comp_apply, operator_at, repr_extent]

theorem step_order (f g : Completion) :
    step f ≤ step g ↔ ∀ X, operator g X ⊆ operator f X := by
  constructor
  · intro h X
    have e := app_mono h (le_refl (reprSet X))
    rw [step_at, step_at, repr_order, extent_repr] at e
    exact e
  intro h
  apply le_of_app_le
  intro p
  rw [step_at, step_at, repr_order]
  exact h _

theorem step_mono {f g : Completion} (h : f ≤ g) : step f ≤ step g := by
  apply le_of_app_le
  intro p
  simp only [step, comp_apply]
  exact app_mono le_rfl (app_mono h le_rfl)

theorem operator_join (f g : Completion) (X : Set ℕ) :
    operator (f ⊔ g) X = operator f X ∩ operator g X := by
  change extent (app (f ⊔ g) (reprSet X)) = _
  rw [sup_app, extent_join]
  rfl

theorem operator_inter (f : Completion) {ι : Type} [Nonempty ι] (X : ι → Set ℕ) :
    operator f (⋂ i, X i) = ⋂ i, operator f (X i) := by
  ext n
  rw [Set.mem_iInter]
  rcases (operator_iff _).mp ⟨f,rfl⟩ n with h | ⟨A,h⟩
  · exact iff_of_false (h _) fun e => h _ (e (Classical.arbitrary _))
  simp only [h, Set.subset_iInter_iff]

/-- Vertices in the output require all their successors to be in the input. -/
def Box (f : Completion) (R : ℕ → ℕ → Prop) :=
  ∀ X i, i ∈ operator f X ↔ ∀ j, R i j → j ∈ X

variable {f g : Completion} {R T : ℕ → ℕ → Prop}

theorem full_iff (f : Completion) :
    app (step f) BOT = app project BOT ↔ operator f Set.univ = Set.univ := by
  have full : extent BOT = Set.univ := Set.eq_univ_of_forall fun _ => bot_apply _
  rw [step, comp_apply, comp_apply, project_eq, ← operator_at, full]

theorem box_iff (f : Completion) :
    (∃ R, Box f R) ↔ app (step f) BOT = app project BOT := by
  rw [full_iff]
  constructor
  · rintro ⟨R,h⟩
    exact Set.eq_univ_of_forall fun i => (h _ _).mpr fun _ _ => trivial
  intro h
  have row (i : ℕ) : ∃ A : Set ℕ, ∀ X, i ∈ operator f X ↔ A ⊆ X := by
    apply ((operator_iff _).mp ⟨f,rfl⟩ i).resolve_left
    intro no
    exact no Set.univ (show i ∈ operator f Set.univ by rw [h]; trivial)
  choose A hA using row
  exact ⟨fun i j => j ∈ A i, fun X i => (hA i X).trans
    ⟨fun sub j hj => sub hj, fun inc _ hj => inc _ hj⟩⟩

theorem Total.box (hf : Total f) : ∃ R, Box f R := (box_iff _).mpr hf.strict

theorem Box.order (hf : Box f R) (hg : Box g T) :
    step f ≤ step g ↔ ∀ i j, R i j → T i j := by
  rw [step_order]
  constructor
  · intro h i j e
    have mem : i ∈ operator g {k | T i k} := (hg _ _).mpr fun _ => id
    exact (hf _ _).mp (h _ mem) j e
  intro h X i hi
  exact (hf _ _).mpr fun j e => (hg _ _).mp hi j (h i j e)

theorem Box.unique (hf : Box f R) (hg : Box f T) : R = T :=
  funext fun i => funext fun j => propext
    ⟨(hf.order hg).mp le_rfl i j, (hg.order hf).mp le_rfl i j⟩

theorem Box.join (hf : Box f R) (hg : Box g T) : Box (f ⊔ g) (fun i j => R i j ∨ T i j) := by
  intro X i
  rw [operator_join, Set.mem_inter_iff, hf, hg]
  exact ⟨fun ⟨a,b⟩ j h => h.elim (a j) (b j),
    fun h => ⟨fun j e => h j (.inl e), fun j e => h j (.inr e)⟩⟩

theorem Box.mul (hf : Box f R) (hg : Box g T) :
    Box (product f g) (fun i j => ∃ k, R i k ∧ T k j) := by
  intro X i
  rw [operator_product]
  change i ∈ operator f (operator g X) ↔ _
  rw [hf]
  exact ⟨by rintro h j ⟨k,e,d⟩; exact (hg _ _).mp (h k e) j d,
    fun h k e => (hg _ _).mpr fun j d => h j ⟨k,e,d⟩⟩

theorem box_bot : Box BOT (fun _ _ => False) := by
  intro X i
  refine iff_of_true ?_ (fun _ h => h.elim)
  change i ∈ extent (app BOT (reprSet X))
  rw [bot_apply]
  exact bot_apply _

theorem box_identity : Box I Eq := by
  intro X i
  change i ∈ extent (app I (reprSet X)) ↔ _
  rw [identity_apply, extent_repr]
  exact ⟨fun h _ e => e ▸ h, fun h => h _ rfl⟩

end Hstar.Observation.Completion.Kernel
