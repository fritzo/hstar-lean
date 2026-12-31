module

public import Hstar.Oracle.UniverseSentence
public import Hstar.Oracle.ClassDomain
public import Hstar.Oracle.ZFCSource
import Hstar.Oracle.MembershipSound

/-! # Source proofs with one additional membership sentence -/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Classes
universe u
variable {p q : Sentence} {n : Nat}

/-- The added sentence may occur anywhere in a finite list of axiom instances. -/
structure Derivation (q p : Sentence) where
  assumptions : List Sentence
  instances : ∀ a ∈ assumptions, PSum (a = q) (ZFC.Axiom a)
  proof : Proof assumptions p

def ordinary (d : ZFC.Derivation p) (q : Sentence) : Derivation q p :=
  ⟨d.assumptions,fun _ k => .inr (d.instances _ k),d.proof⟩

theorem Derivation.valid {A : Type} {e : A → A → Prop}
    (d : Derivation q p) (h : ZFC e) (k : holds e q) : holds e p := by
  have : Nonempty A := ⟨h.empty.choose⟩
  apply Source.sound (r := e) (v := Fin.elim0) d.proof
  intro a j
  cases d.instances a j with
  | inl i => exact i.symm ▸ k
  | inr i => exact i.sound h

def asSet (x : ZFSet.{u}) : Sets Domain.mem.{u} := ⟨Domain.items x,Domain.isSet x⟩

theorem bijective : Function.Bijective asSet.{u} :=
  ⟨fun _ _ h => Domain.injective (congrArg Subtype.val h),fun x => by
    obtain ⟨y,j⟩ := Domain.principal x.property
    exact ⟨y,Subtype.ext j⟩⟩

theorem transport (p : Formula n) (v : Fin n → ZFSet.{u}) :
    p.trueAt (belongs Domain.mem) (asSet ∘ v) ↔ p.trueAt relation v := by
  have k {m} (w : Fin m → ZFSet.{u}) (x : ZFSet.{u}) :
      asSet ∘ Fin.cases x w = Fin.cases (asSet x) (asSet ∘ w) := by
    funext j
    cases j using Fin.cases <;> rfl
  induction p with
  | eq => exact bijective.1.eq_iff
  | mem => exact Domain.member
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | or _ _ ih jh => exact or_congr (ih v) (jh v)
  | imp _ _ ih jh => exact imp_congr (ih v) (jh v)
  | iff _ _ ih jh => exact iff_congr (ih v) (jh v)
  | all p ih =>
    constructor
    · intro h x
      apply (ih _).mp
      rw [k]
      exact h _
    intro h y
    obtain ⟨x,rfl⟩ := bijective.2 y
    rw [← k]
    exact (ih _).mpr (h x)
  | ex p ih =>
    constructor
    · rintro ⟨y,i⟩
      obtain ⟨x,rfl⟩ := bijective.2 y
      rw [← k] at i
      exact ⟨x,(ih _).mp i⟩
    rintro ⟨x,i⟩
    exact ⟨asSet x,by rw [← k]; exact (ih _).mpr i⟩

theorem ground (p : Sentence) : holds (belongs Domain.mem.{u}) p ↔ holds relation.{u} p := by
  have k := transport p (Fin.elim0 : Fin 0 → ZFSet.{u})
  rwa [show asSet ∘ (Fin.elim0 : Fin 0 → ZFSet.{u}) = Fin.elim0 by funext j; exact j.elim0] at k

end Hstar.Membership.Hierarchy
