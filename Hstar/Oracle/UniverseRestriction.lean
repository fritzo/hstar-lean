module

public import Hstar.Oracle.UniverseChain
public import Hstar.Oracle.UniverseIteration

/-! # A chain passing the ambient test gives the nested requests

Truth of the closure test descends to transitive substructures.
No assumption about well-foundedness or external standardness is needed.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
universe u
variable {α : Type u} {e : α → α → Prop} {b : α} {n : Nat}

abbrev Part (e : α → α → Prop) (b : α) := {x // e x b}
def part (e : α → α → Prop) (b : α) (x y : Part e b) := e x.val y.val

def TransitiveAt (e : α → α → Prop) (b : α) := ∀ x, e x b → ∀ y, e y x → e y b

namespace TransitiveAt
variable (t : TransitiveAt e b)
include t

theorem cell (c x y : Part e b) : Rows.Cell (part e b) c x y ↔ Rows.Cell e c.val x.val y.val := by
  constructor
  · rintro ⟨z,i,j,k⟩
    refine ⟨_,i,j,fun w f => ?_⟩
    let d : Part e b := ⟨w,t _ z.property _ f⟩
    rcases k d f with a | a
    · exact .inl (congrArg Subtype.val a)
    right
    intro u
    constructor
    · intro g
      exact ((a ⟨u,t _ d.property _ g⟩).mp g).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl | rfl)
    · exact (a x).mpr (.inl rfl)
    exact (a y).mpr (.inr rfl)
  rintro ⟨z,i,j,k⟩
  refine ⟨⟨z,t _ c.property _ i⟩,i,j,fun w f => ?_⟩
  rcases k _ f with a | a
  · exact .inl (Subtype.ext a)
  exact .inr fun u => (a _).trans (or_congr Subtype.val_inj Subtype.val_inj)

theorem restrict {x : Part e b} (h : passes e x.val) : passes (part e b) x := by
  obtain ⟨s,a,i,⟨d,j,k⟩,l⟩ := h
  refine ⟨⟨fun _ m _ n => s.transitive _ m _ n,?_,?_,?_,?_⟩,?_⟩
  · intro y m z n
    obtain ⟨w,p,q⟩ := s.pair _ m _ n
    exact ⟨⟨w,t _ x.property _ p⟩,p,fun u =>
      (q _).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
  · intro y m
    obtain ⟨w,p,q⟩ := s.union _ m
    refine ⟨⟨w,t _ x.property _ p⟩,p,fun u => (q _).trans ⟨?_,?_⟩⟩
    · exact fun ⟨v,g,h⟩ => ⟨⟨v,t _ y.property _ g⟩,g,h⟩
    exact fun ⟨v,g,h⟩ => ⟨_,g,h⟩
  · intro y m
    obtain ⟨w,p,q⟩ := s.power _ m
    refine ⟨⟨w,t _ x.property _ p⟩,p,fun u => (q _).trans ⟨?_,?_⟩⟩
    · exact fun g v j => g _ j
    exact fun g v j => g ⟨v,t _ u.property _ j⟩ j
  · intro y m c f
    have z := s.images _ m c.val
    have g : ∀ i, e i y.val → ∀ u, e u x.val → ∀ v, e v x.val →
        Rows.Cell e c.val i u ∧ Rows.Cell e c.val i v → u = v := by
      intro i p u q v r j
      exact congrArg Subtype.val (f ⟨i,t _ y.property _ p⟩ p ⟨u,t _ x.property _ q⟩ q
        ⟨v,t _ x.property _ r⟩ r ⟨(t.cell ..).mpr j.1,(t.cell ..).mpr j.2⟩)
    obtain ⟨w,p,q⟩ := z g
    refine ⟨⟨w,t _ x.property _ p⟩,p,fun u => (q _).trans (and_congr Iff.rfl ⟨?_,?_⟩)⟩
    · exact fun ⟨v,r,h⟩ => ⟨⟨v,t _ y.property _ r⟩,r,(t.cell ..).mpr h⟩
    exact fun ⟨v,r,h⟩ => ⟨_,r,(t.cell ..).mp h⟩
  have w := t _ x.property _ i
  refine ⟨⟨a,w⟩,i,⟨⟨d,t _ w _ j⟩,j,fun u => k _⟩,fun y m => ?_⟩
  obtain ⟨z,p,q⟩ := l _ m
  exact ⟨⟨z,t _ w _ p⟩,p,fun u => (q _).trans (or_congr Iff.rfl Subtype.val_inj)⟩

theorem trail {x : α} (i : e x b) (h : Trail e (passes e) n x) :
    Trail (part e b) (passes (part e b)) n ⟨x,i⟩ := by
  induction n generalizing x with
  | zero => exact t.restrict h
  | succ n ih =>
    obtain ⟨s,y,j,k⟩ := h
    exact ⟨t.restrict s,⟨y,t _ i _ j⟩,j,ih (t _ i _ j) k⟩

end TransitiveAt

theorem within_part (e : α → α → Prop) (b : α) (p : Sentence) :
    (within p).trueAt e (Fin.cases b Fin.elim0) ↔ holds (part e b) p := by
  have k : Fin.cases b Fin.elim0 = extend (α := Part e b) Subtype.val b
      (n := 0) Fin.elim0 := by
    funext i
    obtain rfl := Fin.eq_zero i
    change b = extend (α := Part e b) Subtype.val b Fin.elim0 (Fin.last 0)
    rw [extend,Fin.snoc_last]
  rw [k]
  exact relative _ _ Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y => ⟨fun i => ⟨⟨y,i⟩,rfl⟩,fun ⟨x,j⟩ => j ▸ x.property⟩) p _

theorem Trail.towerOf {x : α} (h : Trail e (passes e) n x) : holds e (tower (n + 1)) := by
  induction n generalizing α with
  | zero => exact ⟨x,(universe_iff ..).mpr h⟩
  | succ n ih =>
    obtain ⟨s,y,i,k⟩ := h
    have j : TransitiveAt e x := s.1.transitive
    exact ⟨x,(universe_iff ..).mpr s,(within_part ..).mpr (ih (j.trail i k))⟩

theorem chain_tower (h : holds e (chain n)) : holds e (tower n) := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨_,k⟩ := extract h
    exact k.towerOf

end Hstar.Membership.Hierarchy
