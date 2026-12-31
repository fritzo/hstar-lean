module

public import Hstar.Oracle.FamilyGenerators
public import Hstar.Oracle.ObserverBackground
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.LaxTest
import Hstar.Oracle.ProgramInduction

/-! # Admitting a family generator by one comparison with composition -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc
namespace Presentation
local notation "K" => Term.k
variable {g a c : Ty} {f h t u : Term}

def law : Form 0 :=
  let q : Exp 1 := .ap (.post .b (.lit .b)) (.var 0)
  .all (.imp (.eq (Ordered.join (.var 0) q) q)
    (.all (.imp (.neg (.eq (.ap (.var 1) (.var 0)) (.lit I)))
      (.all (.all (.eq (.ap (.ap (.var 3) (.var 2)) (.var 1))
        (.ap (.ap (.var 3) (.var 2)) (.var 0))))))))

theorem law_iff : law.true o ↔
    ∀ p, Below o p (product o (o.const .b) p) → ∀ i, Mask o (o.ap p i) := by
  simp only [law,Form.true,Form.holds,Form.holds_imp]
  change (∀ p, Below o p (product o (o.const .b) p) → ∀ i, ¬ o.ap p i = o.const I →
    ∀ x y, o.ap (o.ap p i) x = o.ap (o.ap p i) y) ↔ _
  simp only [Mask,imp_iff_not_or,not_not]

theorem model : law.true concrete := by
  apply law_iff.mpr
  intro p k i
  rw [Below,Ordered.concrete_join,sup_eq_right] at k
  have h := (Dependent.Choice.rows p).mp k
  rcases Dependent.test_iff.mp h i with e|e|e
  · right
    change ∀ x y, app (app p i) x = app (app p i) y
    simp only [e,bot_apply,implies_true]
  · exact .inl e
  right
  change ∀ x y, app (app p i) x = app (app p i) y
  simp only [e,top_apply,implies_true]

theorem Gated.from_order (l : fact law ∈ s)
    (h : Proves s (.eq (t.join (.b ◆ t)) (.b ◆ t))) : Gated s t := by
  intro A _ o m x
  have k := law_iff.mp (m.proof (.fire l (fun _ => .k) (fun _ i => nomatch i)))
  have e := m.eq h
  rw [m.join,m.comp] at e
  rw [m.post]
  exact k _ e x

theorem Gated.always : Gated s (K ▹ I) := fun m _ => .inl (m.const ..)

def basis (b : Bool) := (core b ++ wiring) ++ [fact extensional,fact law]

theorem sound (b : Bool) : Certified (basis b) :=
  ((core_certified b).append wiring_ok).append
    (certified_cons (fun _ _ => claim_iff.mpr (extensional_iff.mpr Observed.model.ext))
      (certified_cons (fun _ _ => claim_iff.mpr model) Work.nil))

end Presentation
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
