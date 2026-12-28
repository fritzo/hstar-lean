module

public import Hstar.Oracle.PowerMeet
public import Hstar.Oracle.PositiveInductive

/-! # Numerical sections of impredicative intersections -/

@[expose] public section
namespace Hstar.Power
open Base Observation Completion
variable {Γ : Ctx} {s : Base}

theorem eval_below (ρ : Env Γ) (a b : Term Γ sets) :
    Holds ρ (below a b) ↔ ∀ n : Nat, (eval ρ a : Nat → Prop) n → (eval ρ b : Nat → Prop) n := by
  change (∀ n : Nat, Holds (push (s := num) ρ n) (extn a) →
    Holds (push (s := num) ρ n) (extn b)) ↔ _
  simp only [extn_eval]

theorem eval_least (ρ : Env Γ) (f : Operator Γ) :
    (eval ρ (least f) : Nat → Prop) =
      PosInd.lfpProp (fun X => eval (push (s := sets) ρ X) f) := by
  funext n
  apply propext
  change (∀ X : Nat → Prop, Holds (push (s := sets) (push (s := num) ρ n) X)
    (ren (upRen sets (fun i => .there i)) (pre f)) → X n) ↔ _
  unfold PosInd.lfpProp
  apply forall_congr'
  intro X
  apply imp_congr_left
  have he : (fun {_} i => push (s := sets) (push (s := num) ρ n) X
      (upRen sets (fun j => .there j) i) : Env (sets :: Γ)) = @push Γ sets ρ X := by
    funext t v
    cases v <;> rfl
  rw [Holds, eval_ren, he]
  exact eval_below _ f head

theorem least_section (ρ : Env Γ) (f : Operator Γ) :
    sectionClass ρ (extn (least f)) =
      PosInd.lfpClass DiscreteTestable.nat (fun X => eval (push (s := sets) ρ X) f) := by
  have he : (fun n : Nat => Holds (push (s := num) ρ n) (extn (least f))) =
      PosInd.lfpProp (fun X => eval (push (s := sets) ρ X) f) := by
    rw [← eval_least]
    exact funext fun n => propext (extn_eval _ _ n)
  unfold sectionClass
  rw [he]
  exact (classifies_domStates _ _).unique (PosInd.classifies_lfpClass _ _)

/-- The universal quantifier is a meet when tested against numerical sections. -/
theorem section_le_all_iff (ρ : Env Γ) (q : Pred (num :: Γ)) (p : Pred (s :: num :: Γ)) :
    sectionClass ρ q ≤ sectionClass ρ (.all s p) ↔
      ∀ x : Val s, sectionClass ρ q ≤ sectionClass (push ρ x) (ren exchange p) := by
  have he (x : Val s) (n : Nat) :
      Holds (push (s := num) (push ρ x) n) (ren exchange p) ↔
        Holds (push (push (s := num) ρ n) x) p := by
    have e : (fun {_} i => push (s := num) (push ρ x) n (exchange i) : Env (s :: num :: Γ)) =
        @push (num :: Γ) s (push (s := num) ρ n) x := by
      funext t v
      cases v with
      | here => rfl
      | there w => cases w <;> rfl
    rw [Holds, eval_ren, e]
  have hx (x : Val s) : sectionClass ρ q ≤ sectionClass (push ρ x) (ren exchange p) ↔
      ∀ n : Nat, Holds (push (s := num) ρ n) q →
        Holds (push (s := num) (push ρ x) n) (ren exchange p) :=
    ((classifies_domStates DiscreteTestable.nat _).le_iff
      (classifies_domStates DiscreteTestable.nat _)).symm
  simp only [section_le_iff, hx, he]
  exact ⟨fun h x n a => h n a x, fun h n a x => h x n a⟩

end Hstar.Power
