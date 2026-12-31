module

public import Hstar.Oracle.RelationPrograms
import Hstar.Oracle.RankTransport
import Hstar.Oracle.Semantic
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Directed limits of relation programs

Both application at a fixed function and representation of relations
preserve nonempty directed joins. This also holds for data points with
no finite spelling.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
variable {ι : Type} [Nonempty ι]

theorem app_directed (f : Completion) {p : ι → Completion} (d : Directed (· ≤ ·) p) :
    app f (⨆ i, p i) = ⨆ i, app f (p i) := by
  let a : (Σ i, Below (p i)) → Behavior := fun t => t.2.val
  have j : Directed (· ≤ ·) a := by
    rintro ⟨i,b⟩ ⟨k,c⟩
    obtain ⟨n,u,v⟩ := d i k
    exact ⟨⟨n,⟨b.val ⊔ c.val,(embed_sup_le_iff ..).mpr
      ⟨b.property.trans u,c.property.trans v⟩⟩⟩,le_sup_left,le_sup_right⟩
  have e : (⨆ i, embed (a i)) = ⨆ i, p i := by
    refine le_antisymm (iSup_le fun i => i.2.property.trans (le_iSup p i.1)) (iSup_le fun i => ?_)
    exact (iSup_embed_below _).ge.trans (iSup_le fun b => le_iSup_of_le ⟨i,b⟩ le_rfl)
  refine le_antisymm ?_ (iSup_le fun i => app_mono le_rfl (le_iSup _ i))
  have : Nonempty (Σ i, Below (p i)) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  rw [← e,app_directed_embed f j]
  exact iSup_le fun i => le_iSup_of_le i.1 (app_mono le_rfl i.2.property)

namespace DataPrograms
variable {α β : Type} (A : DataPrograms α) (B : DataPrograms β)
variable {p : ι → α → β → Prop}

omit [Nonempty ι] in
theorem rel_directed (d : Directed (· ≤ ·) p) :
    Directed (· ≤ ·) (fun i => A.rel B (p i)) := by
  intro i j
  obtain ⟨k,u,v⟩ := d i j
  exact ⟨k,(A.rel_le ..).mpr u,(A.rel_le ..).mpr v⟩

theorem rel_union (d : Directed (· ≤ ·) p) :
    A.rel B (fun x y => ∃ i, p i x y) = ⨆ i, A.rel B (p i) := by
  let R := fun x y => ∃ i, p i x y
  let F := fun i => A.rel B (p i)
  have m := A.rel_directed B d
  refine le_antisymm (le_of_app_le fun x => ?_) (iSup_le fun i =>
    (A.rel_le ..).mpr fun _ _ k => ⟨i,k⟩)
  rw [iSup_app_left]
  have j : Directed (· ≤ ·) (fun i => app (F i) x) := by
    intro i l
    obtain ⟨k,u,v⟩ := m i l
    exact ⟨k,app_mono u le_rfl,app_mono v le_rfl⟩
  have z (r : α → β → Prop) :
      app A.project (app (A.rel B r) x) = app (A.rel B r) x := by
    rw [← comp_apply,A.rel_left]
  have k : app A.project (⨆ i, app (F i) x) = ⨆ i, app (F i) x := by
    rw [app_directed _ j]
    exact congrArg iSup (funext fun i => z (p i))
  refine (z R).ge.trans (le_trans ?_ k.le)
  apply (A.normalizes.order _ _).mpr
  intro a h
  apply (A.rel_at B R _ _).mpr
  rintro b ⟨i,t⟩
  exact (A.rel_at B (p i) x a).mp (le_antisymm
    ((app_mono (le_iSup (fun i => app (F i) x) i) le_rfl).trans_eq h) (embed_bot_le _)) _ t

end DataPrograms
end Hstar.Observation.Completion
