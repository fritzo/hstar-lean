module

public import Hstar.Oracle.UnaryPair
public import Hstar.Oracle.BoardShortcut
public import Hstar.Oracle.SequentOrder
import Hstar.Oracle.BoardCompile
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask

/-! # Importing zero-set order without storing an entailment relation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite Spelling Sequent DataTerms
local infixr:60 " ◆ " => Term.comp
local infixl:55 " +ₜ " => Term.join
variable {a : Alphabet}
local notation "U" => Program a

def plus (x y : U) := ap (ap (code a .j) x) y

/-- Two conversions beyond the join laws in the experiment. -/
inductive Transport : Term → Term → Prop where
  | old {x y} : selected.extra x y → Transport x y
  | pull (x y z) : Transport ((x +ₜ y) ◆ z) ((x ◆ z) +ₜ (y ◆ z))
  | strict : Transport (Term.div ◆ Term.bottom) Term.bottom

def ordered : Alphabet := { selected with extra := Transport }

theorem ordered_valid : ordered.Valid := by
  refine ⟨selected_valid.toSplits,?_⟩
  intro x y d
  cases d with
  | old e => exact selected_valid.sound e
  | pull =>
    apply ext_app
    intro t
    simp only [value_comp,comp_apply,Experiment.eval_join,sup_app]
  | strict =>
    apply ext_app
    intro t
    rw [value_comp,Merge.value_div,value_bot,comp_apply,bot_apply,Complement.div_zero]

theorem natural : Logic.Pointwise (plus (a := ordered)) :=
  fun x y z => Quotient.inductionOn₃ x y z fun u v w =>
    (code_eq _ _ _).mpr (.extra (Transport.pull u v w))

theorem least (g : Term) : plus (code ordered g) (code ordered .bottom) = code ordered g :=
  (code_eq _ _ _).mpr (.trans
    (.extra (Transport.old (.old (Experiment.Extra.commute _ _))))
    (.extra (Transport.old (.old (Experiment.Extra.least _)))))

theorem zero_proof {f g : Term} (d : Finite.Below ordered g (Term.div ◆ f)) :
    Proves ordered (Raw.cell ordered (zeroTest f)) (Raw.cell ordered (zeroTest g)) := by
  let c := (Sequent.rules (code ordered ordered.prev) (guardCell ordered)).toLogic
  have strict : dot (code ordered .div) (code ordered .bottom) = code ordered .bottom :=
    (code_eq _ _ _).mpr (.extra Transport.strict)
  exact c.zero natural (code ordered .div) (code ordered .bottom) strict (least g)
    (x := code ordered f) d

theorem zeros {f g : Term} (d : Finite.Below ordered g (Term.div ◆ f)) :
    Judgment tuple (tuple (address ordered (zeroTest f)) (address ordered (zeroTest g))) := by
  rw [address,address,Raw.key_eq,Raw.key_eq,fact_iff (faithful _) ordered_valid]
  exact Board.compile (zero_proof d)

end Hstar.Observation.Completion.Reflection.Board.Unary
