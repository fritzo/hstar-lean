module

public import Hstar.Oracle.ClassDomain
import Hstar.Oracle.ClassChoice
import Hstar.Oracle.MembershipHull

/-! # Countable models for the concrete class axioms

All classes of sets from the lowest universe form an infinite model.
Restrict to a countable elementary substructure. Membership is then one
binary relation on the natural numbers.
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Classes.Domain

private theorem of_has {p : Carrier → Prop} {a : Carrier} (h : SetOf mem p)
    (i : Has mem a p) : IsSet mem a := by
  obtain ⟨b,k,l⟩ := h
  rwa [ext a b (fun z => (i z).trans (l z).symm)]

theorem laws : Laws mem where
  ext := ext
  pair := pair
  union := union
  power := power
  infinity := infinity
  foundation := foundation
  compl _ := form fun _ h => h.1
  join a b := form fun _ h => h.elim (fun k => ⟨a,k⟩) (fun k => ⟨b,k⟩)
  classUnion _ := form fun _ ⟨y,_,k⟩ => ⟨y,k⟩
  pairs a b := form fun _ ⟨x,i,y,j,k⟩ => of_has (pair x y ⟨⟨a,i⟩,⟨b,j⟩⟩) k
  unions a := form fun _ ⟨x,i,j⟩ => of_has (union x ⟨a,i⟩) j
  inters a _ := form fun _ ⟨x,i,_,_,k⟩ => subset (fun z l => ((k z).mp l).1) ⟨a,i⟩
  inverse a := by
    apply form
    rintro z ⟨x,i,h⟩
    obtain ⟨u,k,l⟩ := power x ⟨a,i⟩
    refine subset ?_ k
    intro y j
    exact (l y).mpr fun v w => (h v).mpr ⟨y,j,w⟩
  epsilon := by
    apply form
    rintro z ⟨x,y,i,k⟩
    exact of_has (pair x y ⟨⟨y,i⟩,⟨z,(k y).mpr (.inr rfl)⟩⟩) k
  capture := capture

private def chain : Nat → Ground
  | 0 => ∅
  | n + 1 => {chain n}

private theorem distinct : Function.Injective chain := by
  have later (m : Nat) : chain (m + 1) ≠ chain 0 := by
    intro h
    have i : chain m ∈ chain (m + 1) := ZFSet.mem_singleton.mpr rfl
    rw [h] at i
    exact ZFSet.notMem_empty _ i
  intro m n
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact fun _ => rfl
    | succ n =>
      intro h
      exact (later n h.symm).elim
  | succ m ih =>
    intro h
    cases n with
    | zero => exact (later m h).elim
    | succ n => exact congrArg Nat.succ (ih (ZFSet.singleton_injective h))

theorem wellFounded : WellFounded mem := by
  have k (x : Ground) : Acc mem (items x) := by
    refine ZFSet.inductionOn x (p := fun z => Acc mem (items z)) ?_
    intro y h
    constructor
    rintro _ ⟨z,rfl,i⟩
    exact h z i
  constructor
  intro a
  constructor
  rintro _ ⟨x,rfl,_⟩
  exact k x

theorem satisfies : models mem withChoice := (withChoice_iff mem).mpr ⟨choice,laws⟩

/-- One countable graph works simultaneously for all sentences. -/
theorem elementary : ∃ e : Nat → Nat → Prop, WellFounded e ∧ models e withChoice ∧
    ∀ p, holds e p ↔ holds mem p := by
  obtain ⟨e,w,h⟩ := countable_graph mem (items ∘ chain) (injective.comp distinct)
  exact ⟨e,w wellFounded,fun p i => (h p).mpr (satisfies p i),h⟩

end Hstar.Membership.Classes.Domain
