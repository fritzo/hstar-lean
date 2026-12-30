module

public import Hstar.Oracle.MembershipModels

/-! # External well-foundedness as one second-order induction condition

Induction ranges over all subsets of the domain, including subsets
unavailable to the first-order structure itself.
-/

@[expose] public section
namespace Hstar.Membership
open Power (Ctx Env push Ren upRen)
open Power.Base (num sets)
open Power.Source (Object Subst)
local notation "F" => Power.Source.Formula
local notation "P" => Power.Source.Proof

def induction : F [sets] :=
  .all sets (.imp
    (.all num (.imp
      (.all num (.imp
        (.mem (key (.var .here) (.var (.there .here))) (.var (.there (.there (.there .here)))))
        (.mem (.var .here) (.var (.there (.there .here))))))
      (.mem (.var .here) (.var (.there .here)))))
    (.all num (.mem (.var .here) (.var (.there .here)))))

def founded (t : List Sentence) : F [] := .ex sets (.and (guard t) induction)

theorem induction_iff (ρ : Env []) (a : Nat → Prop) :
    induction.trueAt (push (s := sets) ρ a) ↔ WellFounded (decode a) := by
  change (∀ p : Nat → Prop,
    (∀ x, (∀ y, decode a y x → p y) → p x) → ∀ x, p x) ↔ _
  constructor
  · exact fun h => ⟨h (Acc (decode a)) Acc.intro⟩
  intro h p step x
  exact h.induction x step

theorem founded_iff {t : List Sentence} (ρ : Env []) :
    (founded t).trueAt ρ ↔ ∃ e : Nat → Nat → Prop, models e t ∧ WellFounded e := by
  constructor
  · rintro ⟨a,h,w⟩
    exact ⟨_,(guard_iff ρ a).mp h,(induction_iff ρ a).mp w⟩
  rintro ⟨e,h,w⟩
  refine ⟨encode e,(guard_iff ρ _).mpr ?_,(induction_iff ρ _).mpr ?_⟩
  · rwa [decode_encode]
  rwa [decode_encode]

variable {Γ Δ : Ctx}

private theorem cancelObject {s} (x : Object Γ s) (r : Ren Γ Δ) (σ : Subst Δ Γ)
    (h : ∀ {t} (i : Power.Var Γ t), σ (r i) = .var i) :
    (x.rename r).substitute σ = x := by
  induction x <;> simp only [Object.rename,Object.substitute, *]

theorem cancel (p : F Γ) (r : Ren Γ Δ) (σ : Subst Δ Γ)
    (h : ∀ {t} (i : Power.Var Γ t), σ (r i) = .var i) :
    (p.rename r).substitute σ = p := by
  have next {Γ Δ : Ctx} (r : Ren Γ Δ) (σ : Subst Δ Γ)
      (h : ∀ {t} (i : Power.Var Γ t), σ (r i) = .var i) (b : Power.Base) :
      ∀ {t} (i : Power.Var (b :: Γ) t),
        Subst.lift b σ (upRen b r i) = .var i := by
    intro t i
    cases i with
    | here => rfl
    | there j => exact congrArg (Object.rename (fun i => .there i)) (h j)
  induction p generalizing Δ with
  | eq x y | lt x y | mem x y =>
    rw [Power.Source.Formula.rename,Power.Source.Formula.substitute,
      cancelObject x r σ h,cancelObject y r σ h]
  | neg _ ih =>
    rw [Power.Source.Formula.rename,Power.Source.Formula.substitute,ih r σ h]
  | and _ _ ih jh | or _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    rw [Power.Source.Formula.rename,Power.Source.Formula.substitute,ih r σ h,jh r σ h]
  | all b _ ih | ex b _ ih =>
    rw [Power.Source.Formula.rename,Power.Source.Formula.substitute,ih _ _ (next r σ h b)]

variable {t : List Sentence} {p : Sentence}

/-- Forget the induction condition while retaining the same graph. -/
def forget (t : List Sentence) : P [founded t] (existsGraph t) := by
  refine Power.Source.Proof.exE (s := sets) (b := .and (guard t) induction) .hyp ?_
  let r : Ren [sets] [sets, sets] := upRen sets (fun i => .there i)
  change P [.and (guard t) induction, (founded t).shift sets] (.ex sets ((guard t).rename r))
  apply Power.Source.Proof.exI (.var .here)
  have h : ∀ {s} (i : Power.Var [sets] s), Subst.first (.var .here) (r i) = .var i := by
    intro s i
    cases i with
    | here => rfl
    | there j => exact nomatch j
  rw [Power.Source.Formula.fill,cancel _ _ _ h]
  exact .andL .hyp

def Proof.exportFounded (d : Proof t p) {q : F []}
    (k : P [induction, guard t, p.render] (q.shift sets)) : P [founded t] q := by
  have u : P [] (.imp p.render (.imp (guard t) (.imp induction (q.shift sets)))) :=
    .impI (.impI (.impI k))
  exact .exE .hyp (.impE (.impE (.impE (weaken u _)
    (unpack d.render (.andL .hyp))) (.andL .hyp)) (.andR .hyp))

end Hstar.Membership
