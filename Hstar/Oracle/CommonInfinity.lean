module

public import Hstar.Oracle.RowSelection
public import Hstar.Oracle.UniverseChain
import Hstar.Oracle.UniverseGraph

/-! # A single inductive set belongs to every universe

Separate the members of all inductive sets from one inductive set.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
open Classes (someIn every defines)
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop}

def InductiveSet (e : Rel α) (a : α) :=
  (∃ b, e b a ∧ ∀ x, ¬e x b) ∧ ∀ x, e x a → ∃ y, e y a ∧ ∀ z, e z y ↔ e z x ∨ z = x

def inductiveAt {n : Nat} : Formula (n + 1) :=
  .and (someIn 0 (.all (.neg (.mem 0 1))))
    (every 0 (someIn 1 (defines 0 (.or (.mem 0 2) (.eq 0 2)))))

theorem common (h : ZFC e) :
    ∃ a, InductiveSet e a ∧ ∀ b, InductiveSet e b → ∀ x, e x a → e x b := by
  obtain ⟨b,k⟩ := h.infinity
  obtain ⟨a,g⟩ := h.separation (.all (.imp inductiveAt (.mem 1 0))) (n := 0) Fin.elim0 b
  change ∀ x, e x a ↔ e x b ∧ ∀ c, InductiveSet e c → e x c at g
  refine ⟨a,?_,fun c i x j => ((g x).mp j).2 c i⟩
  obtain ⟨⟨d,l,t⟩,m⟩ := k
  refine ⟨⟨d,(g _).mpr ⟨l,?_⟩,t⟩,?_⟩
  · rintro c ⟨⟨y,u,w⟩,_⟩
    exact h.ext y d (fun z => iff_of_false (w z) (t z)) ▸ u
  intro x j
  obtain ⟨i,r⟩ := (g _).mp j
  obtain ⟨y,u,w⟩ := m _ i
  refine ⟨y,(g _).mpr ⟨u,?_⟩,w⟩
  intro c p
  obtain ⟨z,q,f⟩ := p.2 x (r c p)
  exact h.ext z y (fun v => (f v).trans (w v).symm) ▸ q

theorem common_small (h : SelectionLaws e ok) :
    ∃ a, InductiveSet e a ∧ ∀ U, passes e U → e a U := by
  obtain ⟨a,k,m⟩ := common h.universeOf.zfc
  refine ⟨a,k,fun U s => ?_⟩
  obtain ⟨b,i,j⟩ := s.2
  exact ((cover_iff h U).mpr s).down h.universeOf i (m b j)

end Hstar.Membership.Hierarchy
