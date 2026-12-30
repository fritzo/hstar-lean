module

public import Hstar.Oracle.LocalSpelling
public import Hstar.Oracle.PowerTower

/-! # The ordinary formula induction scheme, with arbitrary parameters
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Shallow
open Power (Ctx Pred)

namespace Sequent
variable {U : Type} [Frame U] {Γ : Ctx}
local notation "B" => basis U

theorem matchesAdvance : MatchesSub (basis U) (Power.advance (Γ := Γ)) (advance U) := by
  constructor
  · intro i
    cases i with
    | here =>
      simp only [Power.advance,Power.head,proj,transNum,advance,(B).hd_push]
      rfl
    | there => simp only [Power.advance,proj,transNum,advance,(B).assoc,(B).tl_push]
  intro i
  cases i with
  | there j =>
    refine ⟨.there j,rfl,?_⟩
    simp only [proj,advance,(B).assoc,(B).tl_push]

theorem formula_induction (d : Cell U) (p : Pred (.num :: Γ)) :
    (language d).translate (Power.numberInd p) = inductionQuery d ((language d).translate p) := by
  simp only [Power.numberInd,Language.translate,Power.atTerm,
    (language d).translate_sub (matchesSub_plugNum B .zero),
    (language d).translate_sub (matchesAdvance (U := U))]
  rw [transNum]
  rfl

end Sequent

open Sequent
namespace LocalData

theorem formula_induction (a : Finite.Alphabet) {Γ : Ctx} (p : Pred (.num :: Γ)) :
    Theorem a (target a (Power.numberInd p)) := by
  apply (target_iff ..).mpr
  rw [conclusion,Sequent.formula_induction]
  exact (rules a).trans ((rules a).truth _) ((rules a).allQueries _)

end LocalData
end Hstar.Observation.Completion.Reflection
