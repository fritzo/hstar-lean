module

public import Hstar.Oracle.Matching

/-! # Extensional membership on a bisimulation quotient

Every graph has a quotient whose elements are determined by their members.
A data presentation is only needed to compile the comparison.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Matching
variable {α β γ : Type} {R : α → α → Prop} {T : β → β → Prop} {S : γ → γ → Prop}
variable {x : α} {y : β} {z : γ}

theorem Similar.refl (R : α → α → Prop) (x : α) : Similar R R x x := by
  refine ⟨{p | p.1 = p.2},?_,rfl⟩
  intro u v e
  change u = v at e
  subst v
  exact ⟨fun i hi => ⟨i,hi,rfl⟩,fun i hi => ⟨i,hi,rfl⟩⟩

theorem Similar.symm (h : Similar R T x y) : Similar T R y x := by
  obtain ⟨U,hU,e⟩ := h
  exact ⟨{p | (p.2,p.1) ∈ U},fun a b m => ⟨(hU b a m).2,(hU b a m).1⟩,e⟩

theorem Similar.trans (h : Similar R T x y) (k : Similar T S y z) : Similar R S x z := by
  obtain ⟨U,hU,e⟩ := h
  obtain ⟨V,hV,f⟩ := k
  refine ⟨{p | ∃ b, (p.1,b) ∈ U ∧ (b,p.2) ∈ V},?_,y,e,f⟩
  rintro a c ⟨b,ab,bc⟩
  constructor
  · intro i hi
    obtain ⟨j,hj,ij⟩ := (hU a b ab).1 i hi
    obtain ⟨l,hl,jl⟩ := (hV b c bc).1 j hj
    exact ⟨l,hl,j,ij,jl⟩
  intro l hl
  obtain ⟨j,hj,jl⟩ := (hV b c bc).2 l hl
  obtain ⟨i,hi,ij⟩ := (hU a b ab).2 j hj
  exact ⟨i,hi,j,ij,jl⟩

theorem Similar.forth (h : Similar R T x y) (u : α) (e : R x u) :
    ∃ v, T y v ∧ Similar R T u v := by
  obtain ⟨U,hU,k⟩ := h
  obtain ⟨v,f,m⟩ := (hU x y k).1 u e
  exact ⟨v,f,U,hU,m⟩

theorem Similar.extend (f : ∀ u, R x u → ∃ v, T y v ∧ Similar R T u v)
    (g : ∀ v, T y v → ∃ u, R x u ∧ Similar R T u v) : Similar R T x y := by
  refine ⟨{p | Similar R T p.1 p.2 ∨ p = (x,y)},?_,Or.inr rfl⟩
  intro a b h
  have k : (∀ i, R a i → ∃ j, T b j ∧ Similar R T i j) ∧
      (∀ j, T b j → ∃ i, R a i ∧ Similar R T i j) := by
    rcases h with (h|h)
    · refine ⟨h.forth,fun j t => ?_⟩
      obtain ⟨i,r,w⟩ := h.symm.forth j t
      exact ⟨i,r,w.symm⟩
    cases h
    exact ⟨f,g⟩
  constructor
  · intro i r
    obtain ⟨j,t,w⟩ := k.1 i r
    exact ⟨j,t,Or.inl w⟩
  intro j t
  obtain ⟨i,r,w⟩ := k.2 j t
  exact ⟨i,r,Or.inl w⟩

def bisimSetoid (R : α → α → Prop) : Setoid α :=
  ⟨Similar R R,Similar.refl R,fun h => h.symm,fun a b => a.trans b⟩

abbrev Object (R : α → α → Prop) := Quotient (bisimSetoid R)

def denote (R : α → α → Prop) (x : α) : Object R := Quotient.mk _ x

theorem denote_eq {a b : α} : denote R a = denote R b ↔ Similar R R a b :=
  ⟨Quotient.exact,fun h => @Quotient.sound α (bisimSetoid R) a b h⟩

def Member (u v : Object R) : Prop :=
  Quotient.liftOn v (fun x => ∃ y, R x y ∧ denote R y = u) (by
    have transfer {x y : α} (h : Similar R R x y) :
        (∃ i, R x i ∧ denote R i = u) → ∃ j, R y j ∧ denote R j = u := by
      rintro ⟨i,r,e⟩
      obtain ⟨j,t,w⟩ := h.forth i r
      exact ⟨j,t,(denote_eq.mpr w).symm.trans e⟩
    intro x y h
    exact propext ⟨transfer h,transfer (Similar.symm h)⟩)

theorem member_at (u : Object R) (x : α) :
    Member u (denote R x) ↔ ∃ y, R x y ∧ denote R y = u := Iff.rfl

theorem extensional {u v : Object R} (h : ∀ w, Member w u ↔ Member w v) : u = v := by
  induction u using Quotient.inductionOn with
  | _ x =>
    induction v using Quotient.inductionOn with
    | _ y =>
      apply denote_eq.mpr
      apply Similar.extend
      · intro i e
        obtain ⟨j,t,k⟩ := (member_at _ y).mp ((h _).mp ((member_at _ x).mpr ⟨i,e,rfl⟩))
        exact ⟨j,t,denote_eq.mp k.symm⟩
      intro j e
      obtain ⟨i,t,k⟩ := (member_at _ x).mp ((h _).mpr ((member_at _ y).mpr ⟨j,e,rfl⟩))
      exact ⟨i,t,denote_eq.mp k⟩

end Hstar.Observation.Completion.Matching
