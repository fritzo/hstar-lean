module

public import Hstar.Oracle.RowSelection
public import Hstar.Oracle.UniverseChain
public import Hstar.Oracle.UniverseCover

/-! # Bound named partial functions by actual sets of ordered pairs

Graph coding is confined to the proof of equivalence. In the resulting
axiom the table acts directly on arguments.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
open Classes (Pair)
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop} {p : Rel α} {x y : α}

theorem asymm (h : Universe e ok) (i : e x y) (j : e y x) : False := by
  obtain ⟨a,k⟩ := h.zfc.pair x y
  have l := (k x).mpr (.inl rfl)
  have m := (k y).mpr (.inr rfl)
  obtain ⟨z,t,u⟩ := h.foundation a ⟨x,l⟩
  rcases (k z).mp t with rfl|rfl
  · exact u y m j
  exact u x l i

theorem fields (h : Universe e ok) {z t : α} (a : Pair e t x y) (b : Pair e z x t)
    (i j : α) : (e i z ∧ ∀ w, e w z → w = i ∨ Pair e w i j) ↔ x = i ∧ y = j := by
  have k := (a x).mpr (.inl rfl)
  have ne : t ≠ x := by
    rintro rfl
    exact asymm h k k
  constructor
  · rintro ⟨u,v⟩
    rcases (b i).mp u with rfl|rfl
    · have f := (v t ((b t).mpr (.inr rfl))).resolve_left ne
      refine ⟨rfl,?_⟩
      rcases (f y).mp ((a y).mpr (.inr rfl)) with rfl | l
      · exact or_self_iff.mp ((a j).mp ((f j).mpr (.inr rfl))) |>.symm
      exact l
    have f := (v x ((b x).mpr (.inl rfl))).resolve_left (Ne.symm ne)
    exact (asymm h k ((f _).mpr (.inl rfl))).elim
  rintro ⟨rfl,rfl⟩
  refine ⟨(b x).mpr (.inl rfl),fun w u => ?_⟩
  rcases (b w).mp u with rfl|rfl
  · exact .inl rfl
  exact .inr a

def paired (e p : Rel α) := matchRows (AddRows Eq p) (rev e)

theorem paired_iff (s : Single p) (i : p x y) (z : α) :
    paired e p x z ↔ Pair e z x y := by
  have k (w : α) : (x = w ∨ p x w) ↔ w = x ∨ w = y :=
    or_congr eq_comm ⟨fun j => s _ _ _ j i,by rintro rfl; exact i⟩
  exact ⟨fun f w => (f w).symm.trans (k w),fun f w => (k w).trans (f w).symm⟩

theorem canonical_graph (h : Universe e ok) (j : ok p) (s : Single p) (a : α) :
    ∃ c, (∀ x y, Rows.Cell e c x y ↔ e x a ∧ p x y) ∧
      ∀ z, e z c → ∃ x y t, e x a ∧ p x y ∧ Pair e t x y ∧ Pair e z x t := by
  have b : ok (paired e p) := h.match_ok (h.join h.eq j) h.rows
  have d : ok (paired e (paired e p)) := h.match_ok (h.join h.eq b) h.rows
  have m : Single (paired e p) := h.match_unique _
  have n : Single (paired e (paired e p)) := h.match_unique _
  obtain ⟨c,f⟩ := h.maps (h.meet (h.dom j) d) (fun _ _ _ i k => n _ _ _ i.2 k.2) a
  refine ⟨c,fun x y => ⟨?_,?_⟩,?_⟩
  · rintro ⟨z,k,u,v⟩
    obtain ⟨i,l,⟨w,g⟩,o⟩ := (f z).mp k
    obtain ⟨t,r⟩ := h.zfc.pair i w
    have q := (paired_iff (e := e) s g t).mpr r
    obtain ⟨rfl,rfl⟩ := (fields h r ((paired_iff m q z).mp o) x y).mp ⟨u,v⟩
    exact ⟨l,g⟩
  · rintro ⟨l,g⟩
    obtain ⟨t,r⟩ := h.zfc.pair x y
    obtain ⟨z,u⟩ := h.zfc.pair x t
    have q := (paired_iff (e := e) s g t).mpr r
    exact ⟨z,(f z).mpr ⟨x,l,⟨y,g⟩,(paired_iff m q z).mpr u⟩,
      (fields h r u x y).mpr ⟨rfl,rfl⟩⟩
  intro z i
  obtain ⟨x,l,⟨y,g⟩,o⟩ := (f z).mp i
  obtain ⟨t,r⟩ := h.zfc.pair x y
  have q := (paired_iff (e := e) s g t).mpr r
  exact ⟨x,y,t,l,g,r,(paired_iff m q z).mp o⟩

theorem graph_set (h : Universe e ok) (j : ok p) (s : Single p) (a : α) :
    ∃ c, ∀ x y, Rows.Cell e c x y ↔ e x a ∧ p x y := by
  obtain ⟨c,i,_⟩ := canonical_graph h j s a
  exact ⟨c,i⟩

theorem Closed.collect {U : α} (s : Closed e U) (h : SelectionLaws e ok) : Collect e ok U := by
  intro p j a k
  have r : ok (fun _ y => e y U) :=
    transport (h.comp (h.point U) h.rows) (by simp)
  obtain ⟨q,l,t,_⟩ := h.select (h.meet j r)
  obtain ⟨c,f⟩ := graph_set h.universeOf l t.single a
  obtain ⟨b,m,g⟩ := s.images a k c (fun x _ y _ z _ i => t.single x y z
    ((f x y).mp i.1).2 ((f x z).mp i.2).2)
  refine ⟨b,m,fun x i y u v => ?_⟩
  obtain ⟨z,w⟩ := t.hit x y ⟨v,u⟩
  exact ⟨z,(g z).mpr ⟨(t.sub x z w).2,x,i,(f x z).mpr ⟨i,w⟩⟩,(t.sub x z w).1⟩

theorem Closed.mix {U : α} (s : Closed e U) : MixIn e U := by
  intro a i
  obtain ⟨b,j,g⟩ := s.union _ i
  obtain ⟨c,k,f⟩ := s.power _ j
  exact ⟨c,k,fun z => (f z).trans (forall_congr' fun w => imp_congr Iff.rfl (g w))⟩

theorem cover_iff (h : SelectionLaws e ok) (U : α) :
    Cover e ok U ↔ passes e U :=
  ⟨fun s => ⟨s.closed h.universeOf,s.infinite⟩,
    fun ⟨s,i⟩ => ⟨s.transitive,i,s.mix,s.collect h⟩⟩

end Hstar.Membership.Hierarchy
