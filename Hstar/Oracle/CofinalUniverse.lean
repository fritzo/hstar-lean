module

public import Hstar.Oracle.RowZFC
public import Hstar.Oracle.UniverseChain
import Hstar.Oracle.UniverseGraph
import Hstar.Oracle.MembershipSound

/-! # A cofinal class of universes

Every set belongs to a universe. This one additional sentence yields
each finite chain. Soundness for the stronger assertion requires a
separate model hypothesis.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop} {n : Nat}

def cofinal : Sentence := .all (.ex (.and (.mem 1 0) (universeAt.rename (fun _ => 0))))

def Cofinal (e : Rel α) (L : α → Prop) := ∀ a, ∃ b, e a b ∧ L b

theorem cofinal_iff (e : Rel α) : holds e cofinal ↔ Cofinal e (passes e) := by
  refine forall_congr' fun x => exists_congr fun y => and_congr Iff.rfl ?_
  rw [Source.rename_truth,universe_iff]
  rfl

theorem Cofinal.trail {L} (g : Cofinal e L) (x : α) (n : Nat) :
    ∃ y, Trail e L n y := by
  induction n with
  | zero =>
    obtain ⟨y,_,k⟩ := g x
    exact ⟨y,k⟩
  | succ n ih =>
    obtain ⟨y,i⟩ := ih
    obtain ⟨z,j,k⟩ := g y
    exact ⟨z,k,y,j,i⟩

theorem insert_level (h : ZFC e) (x s : α) : ∃ t, ∀ y, e y t ↔ y = x ∨ e y s := by
  obtain ⟨a,k⟩ := h.pair x x
  obtain ⟨b,j⟩ := h.pair a s
  obtain ⟨t,g⟩ := h.union b
  refine ⟨t,fun y => (g y).trans ?_⟩
  simp only [j,or_and_right,exists_or,exists_eq_left,k,or_self]

theorem gather (h : ZFC e) {x : α} {P : α → Prop} (g : Trail e P n x) :
    ∃ s, (∀ a, e a s → P a) ∧ Trail e (fun y => e y s) n x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨s,j⟩ := h.pair x x
    exact ⟨s,fun a i => (or_self_iff.mp ((j a).mp i)).symm ▸ g,(j x).mpr (.inl rfl)⟩
  | succ n ih =>
    obtain ⟨p,y,i,k⟩ := g
    obtain ⟨s,j,t⟩ := ih k
    obtain ⟨a,l⟩ := insert_level h x s
    refine ⟨a,?_,(l _).mpr (.inl rfl),y,i,t.weaken (fun _ v => (l _).mpr (.inr v))⟩
    intro u m
    rcases (l u).mp m with rfl|m
    · exact p
    exact j u m

theorem cofinal_chain (h : ZFC e) (g : holds e cofinal) (n : Nat) : holds e (chain n) := by
  cases n with
  | zero => exact fun _ => rfl
  | succ n =>
    obtain ⟨x,k⟩ := ((cofinal_iff e).mp g).trail h.empty.choose n
    obtain ⟨s,l,t⟩ := gather h k
    exact (chain_iff ..).mpr ⟨s,l,x,t⟩

theorem named_levels (h : Universe e ok) : ok (fun x _ => passes e x) := by
  have k := (h.closed_of_limit h.maps h.limit).represents (n := 0)
    (universeAt.rename (fun _ => 0)) Fin.elim0
  apply transport k
  intro x y
  rw [Source.rename_truth,universe_iff]
  rfl

theorem Cofinal.proper {L} (g : Cofinal e L) (h : Universe e ok) (s : α) :
    ∃ x, L x ∧ ¬e x s := by
  obtain ⟨x,i,j⟩ := g s
  exact ⟨x,j,asymm h i⟩

end Hstar.Membership.Hierarchy
