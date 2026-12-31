module

public import Hstar.Oracle.NamedPredicate
public import Hstar.Oracle.RefinementLogic
import Hstar.Oracle.AuditPrograms

/-! # A singleton refinement for fixed points

Uniqueness has a purely equational specification with one bound variable.
The only recursion equation needed to exhibit the inhabitant is beta.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
open Work.Signed
local notation "Y" => Term.leastFixedPoint
local notation "I" => Term.identity
local notation "K" => Term.k
namespace FixedType

def statement (f : Term) : Form 0 :=
  .all ((Form.eq (.post f (.var 0)) (.var 0)).imp (.eq (.var 0) (.lit (Y ▹ f))))

def Single (o : Ops A) (f : Term) := ∀ x, o.post f x = x → x = o.const (Y ▹ f)

theorem statement_iff (f : Term) : (statement f).true o ↔ Single o f := by
  simp only [statement,Form.true,Form.holds,Form.holds_imp,Exp.run,Fin.cases_zero,Single]

theorem correct : Named.Correct .unique statement := by
  intro f
  rw [statement_iff]
  change UniqueFix (DataTerms.value f) ↔
    ∀ x, app (DataTerms.value f) x = x → x = DataTerms.value (Y ▹ f)
  rw [DataTerms.value_app]
  exact ⟨fun u _ h => u.solve h,fun h => UniqueFix.iff_fixed.mpr
    ⟨_,(UniqueFix.unfold _).symm,h⟩⟩

def bridges := Named.bridges .unique statement

theorem sound : Certified bridges := Named.sound _ _ correct

variable (d : core b ⊆ s)
include d

theorem unfold (f : Term) : Proves s (.eq (Y ▹ f) (f ▹ (Y ▹ f))) := by
  apply Work.equations d
  apply Delta.red.beta
  rw [Audit.act,Audit.act,Audit.act]
  exact Audit.unfold_fixed _

def fixed (f : Term) := Ty.equal f I

theorem fixed_iff (m : Interprets o s) (f : Term) (x : A) :
    Ty.Has o (fixed f) x ↔ o.post f x = x := by
  rw [fixed,Ty.equal_iff m d,m.identity]

theorem inhabited (m : Interprets o s) (f : Term) :
    Ty.Has o (fixed f) (o.const (Y ▹ f)) := by
  rw [fixed_iff d m,m.post,← m.ap]
  exact (m.eq (unfold d f)).symm

theorem subsingleton (m : Interprets o s) (f : Term) :
    Single o f ↔ ∀ x y, Ty.Has o (fixed f) x → Ty.Has o (fixed f) y → x = y := by
  exact ⟨fun u x y h k => (u _ ((fixed_iff d m f x).mp h)).trans
    (u _ ((fixed_iff d m f y).mp k)).symm,
    fun h x i => h x _ ((fixed_iff d m f x).mpr i) (inhabited d m f)⟩

variable (n : Native.bridges ⊆ s) (j : bridges ⊆ s) (q : wiring ⊆ s)
include n j q

theorem unique_iff (f : Term) :
    Proves s (.yes .unique f) ↔ Proves s ((fixed f).sub (Ty.equal I (K ▹ (Y ▹ f)))) := by
  rw [Ty.sub_iff d q]
  have k : Proves s (.yes .unique f) ↔ Proves s (claim (statement f)) :=
    Named.interprets .unique statement d n j (x := .yes .unique f) (Or.inl rfl)
  rw [k]
  constructor
  · intro h A _ o m x i
    rw [Ty.equal_iff m d,m.identity,m.const]
    exact (statement_iff f).mp (m.proof h) x ((fixed_iff d m f x).mp i)
  intro h
  apply by_models d q
  intro A _ o m
  apply (statement_iff f).mpr
  intro x i
  have e := h m x ((fixed_iff d m f x).mpr i)
  rwa [Ty.equal_iff m d,m.identity,m.const] at e

end FixedType
end Hstar.Observation.Completion.Reflection.FirstOrder
