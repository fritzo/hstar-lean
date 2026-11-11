module

public import Hstar.GenericABindAdequacy
public import Hstar.GenericABindPure
import Hstar.ClockedProjection
import Hstar.ClockedStrictness
import Hstar.HeadReadback
import Hstar.GenericABindHeadLaws

/-! Concrete head costs reduce single-binder dominance to successful
retraction states whose arguments expose balanced section heads. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

/-- Concrete interpretation of a single pair and the temporary rigid names. -/
inductive PairAtoms (r sec : Code) : Atom → Code → Prop where
  | rigid (name : Nat) : PairAtoms r sec (.rigid name) .top
  | retract : PairAtoms r sec (.retract 0) r
  | sectionCode : PairAtoms r sec (.sec 0) sec

/-- The residual retraction case has at least one balanced section
exposure. A mismatched exposure or a finite forwarding defect would
already suffice for success with the entire pending stack. -/
def BalancedInputAt (pair next : Nat) (x : Expr 0) : Prop :=
  (∃ last h, Exposes next x [] last h) ∧
  (∀ last h, Exposes next x [] last h → h.matches pair) ∧
  (∀ mid z payload fields (i : Nat) (arg : Expr 0) name,
    Exposes next x [] mid ⟨z, some (.sec pair), payload :: fields⟩ →
    fields.length = z.length → fields[i]? = some arg → z[i]? = some name →
    ¬ ∃ last, BadForward mid (arg.round (z.filter (· != name))) name last)

abbrev BalancedInput := BalancedInputAt 0

/-- The remaining cost induction obligation for G3. The case of an
explicit application of the section is already covered by cancellation. -/
def BalancedRetractionStep : Prop :=
  ∀ (r sec : Code), Algebra.Admissible (ofCode r) (ofCode sec) →
    ∀ fuel, (∀ k, k < fuel → FlatCode.LiftAt (PairAtoms r sec) k) →
      ∀ (next : Nat) (x : Expr 0) (c : Code) (xs : List (Expr 0)) (cs : List Code) (pad : Nat),
        FlatCode (PairAtoms r sec) x c → List.Forall₂ (FlatCode (PairAtoms r sec)) xs cs →
        (∀ y : Expr 0, x ≠ .app (.atom (.sec 0)) y) → BalancedInput next x →
        Within fuel r (c :: (cs ++ List.replicate pad .top)) →
          ∃ last h, Exposes next (.atom (.retract 0)) (x :: xs) last h

theorem lift_of_balanced_retraction (step : BalancedRetractionStep) (r sec : Code)
    (hadm : Algebra.Admissible (ofCode r) (ofCode sec)) (fuel : Nat) :
    FlatCode.LiftAt (PairAtoms r sec) fuel := by
  apply FlatCode.lift PairAtoms.rigid ?_ fuel
  intro fuel ih next a c args cs pad ha hs hw
  cases ha with
  | rigid name => exact ⟨next, _, .atom (by intro i he; cases he)⟩
  | sectionCode => exact ⟨next, _, .atom (by intro i he; cases he)⟩
  | retract =>
    cases hs with
    | nil => exact ⟨next, _, .atom (by intros; rfl)⟩
    | @cons x c xs cs hx hxs =>
      change Within fuel r (c :: (cs ++ List.replicate pad .top)) at hw
      classical
      by_cases hliteral : ∃ y : Expr 0, x = .app (.atom (.sec 0)) y
      · obtain ⟨y, rfl⟩ := hliteral
        cases hx with
        | app hf hy =>
          cases hf with
          | atom hf =>
            cases hf
            obtain ⟨cost, hcost, hrun⟩ := admissible_cancel_head_cost r sec hadm hw
            obtain ⟨last, h, he⟩ := ih cost hcost next _ _ xs cs pad hy hxs hrun
            have hc := (retract_section_head 0 next last y xs h).mpr he
            cases hc with
            | app hc => exact ⟨last, h, hc⟩
      by_cases hmis : ∃ mid h, Exposes next x [] mid h ∧ ¬ h.matches 0
      · obtain ⟨mid, h, he, hn⟩ := hmis
        exact ⟨mid, .top, .mismatch he hn⟩
      by_cases hbad : ∃ (mid : Nat) (z : List Nat) (payload : Expr 0)
          (fields : List (Expr 0)) (i : Nat) (arg : Expr 0) (name last : Nat),
          Exposes next x [] mid ⟨z, some (.sec 0), payload :: fields⟩ ∧
          fields.length = z.length ∧ fields[i]? = some arg ∧ z[i]? = some name ∧
          BadForward mid (arg.round (z.filter (· != name))) name last
      · obtain ⟨mid, z, payload, fields, i, arg, name, last, he, hl, hf, hn, hb⟩ := hbad
        exact ⟨last, .top, .forwarding he hl hf hn hb⟩
      obtain ⟨arity, cost, hcost, hrun⟩ := admissible_head_argument_cost r sec hadm hw
      have he := ih cost hcost next x c [] [] arity hx .nil hrun
      apply step r sec hadm fuel ih next x c xs cs pad hx hxs _ ⟨he, ?_, ?_⟩ hw
      · intro y hy
        exact hliteral ⟨y, hy⟩
      · intro last h hr
        by_contra hn
        exact hmis ⟨last, h, hr, hn⟩
      · rintro mid z payload fields i arg name hr hl hf hn ⟨last, hb⟩
        exact hbad ⟨mid, z, payload, fields, i, arg, name, last, hr, hl, hf, hn, hb⟩

theorem dominance_of_balanced_retraction (step : BalancedRetractionStep) : Dominance := by
  intro f xs r sec hadm hpos
  obtain ⟨r, rfl⟩ : ∃ c : Code, ofCode c = r := Quotient.inductionOn r (fun c => ⟨c, rfl⟩)
  obtain ⟨sec, rfl⟩ : ∃ c : Code, ofCode c = sec := Quotient.inductionOn sec (fun c => ⟨c, rfl⟩)
  let c : Code := .app (.app (.ofTerm f) r) sec
  let cs := xs.map Code.ofTerm
  have hs : List.Forall₂ (FlatCode (PairAtoms r sec))
      (xs.map (fun t => .code (.ofTerm t))) cs := by
    clear hpos
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (.code _) ih
  have hrun : Probe c cs := by
    apply (converges_applyArgs _ _).mp
    apply (Behavior.converges_iff_ne_bot _).mpr
    rw [ofCode_applyArgs]
    change applyList (app (app (ofCode (.ofTerm f)) (ofCode r)) (ofCode sec))
      (cs.map ofCode) ≠ ⊥
    simpa only [cs, List.map_map, Function.comp_def, ← Behavior.denote_eq] using hpos
  obtain ⟨pad, hpad⟩ := hrun
  obtain ⟨fuel, hw⟩ := hpad.bounded
  exact lift_of_balanced_retraction step r sec hadm fuel 1 _ c _ cs pad
    (.app (.app (.code _) (.atom .retract)) (.atom .sectionCode)) hs hw

end Hstar.GenericABind
