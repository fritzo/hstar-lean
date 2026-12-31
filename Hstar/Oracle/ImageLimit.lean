module

public import Hstar.Oracle.RelationPrograms
public import Hstar.Oracle.SmallAction
import Hstar.Oracle.ProgramImages
import Hstar.Oracle.RelationLimits
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Mathlib.SetTheory.Ordinal.Rank

/-! # Direct images of total maps cannot be chosen continuously

Approximate identity by its finite restrictions. Each restriction extends
to a named total function that changes an infinite set. Continuous
selection would therefore fail to recognize identity at that set.
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Relations
variable {α : Type} {e : Rel α} {ok : Rel α → Prop}

theorem Limit.unbounded (h : Limit e) (w : WellFounded e) :
    ∃ a, ∀ s : Finset α, ∃ x, e x a ∧ x ∉ s := by
  classical
  obtain ⟨a,⟨b,i,_⟩,k⟩ := h
  refine ⟨a,fun s => ?_⟩
  by_contra j
  have sub (x) (m : e x a) : x ∈ s := Classical.byContradiction fun t => j ⟨_,m,t⟩
  let t := s.filter (fun x => e x a)
  have m (x) (v : e x a) : x ∈ t := Finset.mem_filter.mpr ⟨sub x v,v⟩
  let : WellFounded e := w
  obtain ⟨y,l,u⟩ := t.exists_max_image (WellFounded.rank e) ⟨_,m b i⟩
  obtain ⟨z,f,g⟩ := k y (Finset.mem_filter.mp l).2
  exact (not_lt_of_ge (u z (m z f))) (WellFounded.rank_lt_of_rel ((g y).mpr (.inr rfl)))

def clip (s : Finset α) : Rel α := fun x y => x ∈ s ∧ x = y

def divert (s : Finset α) (a : α) : Rel α :=
  fun x y => clip s x y ∨ x ∉ s ∧ a = y

theorem clips : Directed (· ≤ ·) (clip (α := α)) := by
  classical
  intro s t
  exact ⟨s ∪ t,fun _ _ i => ⟨Finset.mem_union_left _ i.1,i.2⟩,
    fun _ _ i => ⟨Finset.mem_union_right _ i.1,i.2⟩⟩

theorem clip_union : (fun x y : α => ∃ s : Finset α, clip s x y) = Eq :=
  same fun x _ => ⟨fun ⟨_,i⟩ => i.2,fun k => ⟨{x},Finset.mem_singleton_self _,k⟩⟩

theorem Basis.divert_ok (h : Basis e ok) (s : Finset α) (a : α) : ok (divert s a) := by
  classical
  have i : ok (fun x _ => x ∈ s) := by
    induction s using Finset.induction_on with
    | empty => exact transport (h.neg h.any) (by simp)
    | @insert x s _ ih =>
      exact transport (h.join (h.converse (h.point x)) ih) (by simp [eq_comm])
  exact h.join (h.meet i h.eq) (h.meet (h.neg i) (h.point a))

theorem divert_map (s : Finset α) (a : α) : Mapping (divert s a) := by
  constructor
  · rintro x y z (⟨i,rfl⟩|⟨i,rfl⟩) (⟨j,rfl⟩|⟨j,rfl⟩)
    · rfl
    · exact (j i).elim
    · exact (i j).elim
    · rfl
  intro x
  by_cases i : x ∈ s
  · exact ⟨_,.inl ⟨i,rfl⟩⟩
  exact ⟨_,.inr ⟨i,rfl⟩⟩

theorem Acts.divert_ne {a : α} {s : Finset α} {f : Rel α}
    (h : Acts e ok (divert s a) f) (w : WellFounded e)
    (k : ∃ x, e x a ∧ x ∉ s) : ¬ f a a := by
  intro i
  obtain ⟨x,j,l⟩ := k
  have u : Relations.mul (rev e) (divert s a) a a := ⟨x,j,.inr ⟨l,rfl⟩⟩
  rw [← h.2.2.2] at u
  exact w.irrefl.irrefl a ((h.2.2.1.eval i (rev e) a).mp u)

end Hstar.Membership.Relations

namespace Hstar.Observation.Completion.DataPrograms
open Hstar.Membership.Relations
local notation "BOT" => embed (⊥ : Behavior)

theorem no_total_lift {α : Type} (A : DataPrograms α) {e : Rel α} {ok : Rel α → Prop}
    (h : Universe e ok) (w : WellFounded e) :
    ¬ ∃ l, ∀ r, ok r → Mapping r → ∃ f, Acts e ok r f ∧ app l (A.rel A r) = A.rel A f := by
  rintro ⟨l,k⟩
  obtain ⟨a,t⟩ := h.limit.unbounded w
  let p := A.space.name {x | x ≠ a}
  have read (x : α) : app p (A.point x) = BOT ↔ x ≠ a := Set.ext_iff.mp (A.space.read_name _) x
  have q (s : Finset α) : app (app (app l (A.rel A (clip s))) p) (A.point a) = BOT := by
    obtain ⟨f,i,j⟩ := k _ (h.divert_ok s a) (divert_map s a)
    have u : A.rel A (clip s) ≤ A.rel A (divert s a) :=
      A.rel_order.mpr fun _ _ b => .inl b
    have m := app_mono (le_refl l) u
    rw [j] at m
    refine le_antisymm ((app_mono (app_mono m le_rfl) le_rfl).trans_eq ?_) (embed_bot_le _)
    apply (A.rel_at A f _ _).mpr
    exact fun x v => (read x).mpr (fun z => i.divert_ne w (t s) (z ▸ v))
  obtain ⟨f,i,j⟩ := k _ h.eq id_map
  rw [i.unique h.identity h.toBasis] at j
  have u := A.rel_union A (clips (α := α))
  rw [clip_union] at u
  have bad : app (app (A.rel A Eq) p) (A.point a) = BOT := by
    rw [← j,u,app_directed _ (A.rel_directed _ clips),iSup_app_left,iSup_app_left]
    simp only [q,iSup_const]
  exact (read a).mp ((A.rel_at A Eq _ a).mp bad a rfl) rfl

end Hstar.Observation.Completion.DataPrograms
