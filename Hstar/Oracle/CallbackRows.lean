module

public import Hstar.Oracle.RowFactor
public import Hstar.Oracle.RelationPrograms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback

/-! # Sets as callbacks

Points act by evaluation. A collection is the join of the points below
it. A table is any program taking points to collections by composition
on the right. Its behavior elsewhere is immaterial.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Callbacks
open Generation (box box_at)
open Hstar.Membership.Relations
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local infixr:65 " ◆ " => comp
variable {α : Type} (A : DataPrograms α)

def pt (i : α) := app box (A.point i)

def Row (r : Completion) := ∀ q, (∀ i, pt A i ≤ r → pt A i ≤ q) → r ≤ q

def Table (f : Completion) := ∀ i, Row A (pt A i ◆ f)

def edge (f : Completion) : Rel α := fun i j => pt A j ≤ pt A i ◆ f

def collect (p : α → Prop) := ⨆ i, ⨆ (_ : p i), pt A i

theorem collect_le (p : α → Prop) (q : Completion) :
    collect A p ≤ q ↔ ∀ i, p i → pt A i ≤ q := by
  simp only [collect,iSup_le_iff]

theorem collect_iff (p : α → Prop) (i : α) : pt A i ≤ collect A p ↔ p i := by
  refine ⟨fun h => ?_,fun k => (collect_le A p _).mp le_rfl _ k⟩
  by_contra k
  let t := app A.test (A.point i)
  have m : app (collect A p) t ≤ BOT := by
    simp only [collect,pt,iSup_app_left,box_at,iSup_le_iff]
    intro j l
    exact (A.diff i j (fun e => k (e.symm ▸ l))).le
  have z := (app_mono h le_rfl).trans m
  rw [pt,box_at,show app t (A.point i) = I from A.same _] at z
  exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm z (embed_bot_le _)))

theorem collect_row (p : α → Prop) : Row A (collect A p) :=
  fun _ h => (collect_le A _ _).mpr fun i j => h i ((collect_iff A p i).mpr j)

variable {A} {p q f g : Completion}

theorem Row.eq (h : Row A p) : collect A (fun i => pt A i ≤ p) = p :=
  le_antisymm ((collect_le A (fun i => pt A i ≤ p) p).mpr fun _ => id)
    (h _ fun i => (collect_iff A (fun j => pt A j ≤ p) i).mpr)

theorem Row.ext (h : Row A p) (k : Row A q) (j : ∀ i, pt A i ≤ p ↔ pt A i ≤ q) : p = q :=
  le_antisymm (h _ fun i => (j i).mp) (k _ fun i => (j i).mpr)

theorem point_row (A : DataPrograms α) (i : α) : Row A (pt A i) :=
  fun _ h => h i le_rfl

theorem point_le (A : DataPrograms α) (i j : α) : pt A j ≤ pt A i ↔ i = j := by
  have a : collect A (fun k => i = k) = pt A i := by simp [collect]
  exact a ▸ collect_iff A (fun k => i = k) j

theorem Row.join (h : Row A p) (k : Row A q) : Row A (p ⊔ q) :=
  fun z i => sup_le (h z fun a j => i a (j.trans le_sup_left))
    (k z fun a j => i a (j.trans le_sup_right))

theorem Row.join_iff (h : Row A p) (k : Row A q) (i : α) :
    pt A i ≤ p ⊔ q ↔ pt A i ≤ p ∨ pt A i ≤ q := by
  have e : collect A (fun j => pt A j ≤ p ∨ pt A j ≤ q) = p ⊔ q := by
    refine le_antisymm ((collect_le ..).mpr fun j a =>
      a.elim (fun t => t.trans le_sup_left) (fun t => t.trans le_sup_right)) ?_
    exact sup_le (h _ fun j a => (collect_iff ..).mpr (.inl a))
      (k _ fun j a => (collect_iff ..).mpr (.inr a))
  exact e ▸ collect_iff A _ i

theorem assoc (p f g : Completion) : (p ◆ f) ◆ g = p ◆ f ◆ g := by
  apply ext_app
  simp only [comp_apply,implies_true]

theorem point_apply (A : DataPrograms α) (i : α) (f p : Completion) :
    app (pt A i ◆ f) p = app (app f p) (A.point i) := by rw [comp_apply,pt,box_at]

theorem Row.product (h : Row A p) (k : Table A f) :
    collect A (fun j => ∃ i, pt A i ≤ p ∧ edge A f i j) = p ◆ f := by
  apply le_antisymm
  · apply (collect_le ..).mpr
    rintro j ⟨i,t,b⟩
    exact b.trans (comp_mono t le_rfl)
  have m (i) (t : pt A i ≤ p) :
      pt A i ◆ f ≤ collect A (fun j => ∃ i, pt A i ≤ p ∧ edge A f i j) :=
    k i _ fun j u => (collect_iff ..).mpr ⟨i,t,u⟩
  apply le_of_app_le
  intro x
  rw [comp_apply]
  conv_lhs => rw [← h.eq,collect,iSup_app_left]
  apply iSup_le
  intro i
  rw [iSup_app_left]
  apply iSup_le
  intro t
  exact (comp_apply ..).ge.trans (app_mono (m i t) (le_refl x))

theorem Row.comp (h : Row A p) (k : Table A f) : Row A (p ◆ f) := by
  rw [← h.product k]
  exact collect_row _ _

theorem Table.comp (h : Table A f) (k : Table A g) : Table A (f ◆ g) :=
  fun i => by rw [← assoc]; exact (h i).comp k

theorem Table.mul (h : Table A f) (k : Table A g) :
    edge A (f ◆ g) = Hstar.Membership.Relations.mul (edge A f) (edge A g) := by
  apply Hstar.Membership.Relations.same
  intro i j
  change pt A j ≤ pt A i ◆ f ◆ g ↔ _
  rw [← assoc,← (h i).product k,collect_iff]
  rfl

theorem Table.join (h : Table A f) (k : Table A g) : Table A (f ⊔ g) ∧
    edge A (f ⊔ g) = AddRows (edge A f) (edge A g) := by
  have a (i) : pt A i ◆ (f ⊔ g) = (pt A i ◆ f) ⊔ (pt A i ◆ g) := by
    apply ext_app
    intro x
    rw [point_apply,sup_app,sup_app,sup_app,point_apply,point_apply]
  refine ⟨fun i => by rw [a]; exact (h i).join (k i), Hstar.Membership.Relations.same fun i j => ?_⟩
  change pt A j ≤ pt A i ◆ (f ⊔ g) ↔ _
  rw [a]
  exact (h i).join_iff (k i) j

variable (A)

theorem tabulate (r : Rel α) (i : α) :
    pt A i ◆ A.relTable A r = collect A (r i) := by
  apply ext_app
  intro x
  rw [point_apply]
  simp only [DataPrograms.relTable,collect,pt,iSup_app_left,comp_apply,tran_apply,box_at]
  refine le_antisymm (iSup_le fun j => iSup_le fun l => iSup_le fun k => ?_)
    (iSup_le fun j => iSup_le fun k => ?_)
  · by_cases e : j = i
    · subst j
      rw [A.same,identity_apply]
      exact le_iSup_of_le l (le_iSup_of_le k le_rfl)
    rw [A.diff _ _ e,bot_apply]
    exact embed_bot_le _
  apply le_iSup_of_le i
  apply le_iSup_of_le j
  apply le_iSup_of_le k
  rw [A.same,identity_apply]

theorem table (r : Rel α) : Table A (A.relTable A r) :=
  fun i => by rw [tabulate]; exact collect_row _ _

theorem read (r : Rel α) : edge A (A.relTable A r) = r := by
  apply Hstar.Membership.Relations.same
  intro i j
  rw [edge,tabulate,collect_iff]

end Hstar.Observation.Completion.Callbacks
