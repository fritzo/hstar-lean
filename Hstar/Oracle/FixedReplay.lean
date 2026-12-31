module

public import Hstar.Oracle.ProgramInterpretation
public import Hstar.Oracle.WorkUniqueness
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.FixedType
import Hstar.Oracle.WorkOrbit

/-! # A local replay of the commuting fixed point rule

Application of a pointwise sequent at a closed argument only needs the
constant case of composition. No order or classical induction is used.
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
open Sequent
variable (d : core b ⊆ s)
include d

theorem instanceOf {f g h z : Term} (x : Term)
    (a : Proves s (seq (Flat.Spell.atom f g) (Flat.Spell.atom h z)))
    (e : Proves s (.eq (f ◆ x) (g ◆ x))) : Proves s (.eq (h ◆ x) (z ◆ x)) := by
  have c : Logic (relation s) := (reads d).logic
  have w := (Reading.translate d (.eq f g) (.eq h z)).mp a
  have t := c.pull w (lit x)
  change relation s ((Cell.eq _ _).pull _) ((Cell.eq _ _).pull _) at t
  erw [Cell.eq_pull,Cell.eq_pull] at t
  exact (equality_exchange d _ _).mp
    ((Reading.translate d .unit (.eq _ _)).mpr (c.trans (context_eq d e _) t))

def wire := two fun x y => ⟨[],.eq (x ◆ (K ▹ y)) (K ▹ (x ▹ y))⟩

omit d in
theorem wire_in : wire ∈ wiring := .tail _ (.head _)

theorem constant (x y : Term) : Proves s (.eq (K ▹ x ▹ y) x) := by
  apply Work.equations d
  apply Delta.red.beta
  rw [Audit.act,Audit.act,Algebra.k_apply]

theorem apply_comp (f g x : Term) : Proves s (.eq ((f ◆ g) ▹ x) (f ▹ (g ▹ x))) := by
  apply Work.equations d
  apply Delta.red.beta
  rw [Audit.act,Audit.compose,Audit.act,Audit.act]

theorem transport {f g h x : Term} (e : Proves s (.eq (g ◆ f) (h ◆ g)))
    (j : Proves s (.eq (f ▹ x) x)) : Proves s (.eq (h ▹ (g ▹ x)) (g ▹ x)) :=
  .trans (.symm (apply_comp d h g x)) (.trans (.ap (.symm e) (.refl x))
    (.trans (apply_comp d g f x) (.ap (.refl g) j)))

variable (w : wire ∈ s)
include w

omit d in
theorem lift_const (x y : Term) : Proves s (.eq (x ◆ (K ▹ y)) (K ▹ (x ▹ y))) :=
  .fire w (fun i => if i = 0 then x else y) (fun _ i => nomatch i)

theorem evaluate {f g h z : Term} (x : Term)
    (a : Proves s (seq (Flat.Spell.atom f g) (Flat.Spell.atom h z)))
    (e : Proves s (.eq (f ▹ x) (g ▹ x))) : Proves s (.eq (h ▹ x) (z ▹ x)) := by
  have i := instanceOf d (K ▹ x) a (.trans (lift_const w f x)
    (.trans (.ap (.refl K) e) (.symm (lift_const w g x))))
  have j := Proves.ap i (.refl K)
  exact .trans (.symm (.trans (apply_comp d h _ _) (.ap (.refl _) (constant d x K))))
    (.trans j (.trans (apply_comp d z _ _) (.ap (.refl _) (constant d x K))))

theorem solve {x f : Term} (a : Proves s (Work.Fixed.solve f))
    (e : Proves s (.eq (f ▹ x) x)) : Proves s (.eq x (Y ▹ f)) := by
  have r : Proves s (.eq (I ▹ x) x) := by
    apply Work.equations d
    apply Delta.red.beta
    rw [Audit.act,Algebra.identity_apply]
  exact .trans (.symm r) (.trans
    (evaluate d w (f := f) (g := I) (h := I) (z := K ▹ (Y ▹ f)) x a (.trans e (.symm r)))
    (constant d _ _))

theorem fusion {f g h : Term} (a : Proves s (Work.Fixed.solve h))
    (e : Proves s (.eq (g ◆ f) (h ◆ g))) : Proves s (.eq (g ▹ (Y ▹ f)) (Y ▹ h)) :=
  solve d w a (transport d e (.symm (unfold d f)))

end FixedType
end Hstar.Observation.Completion.Reflection.FirstOrder
