module

public import Hstar.Oracle.LocalEquations
public import Hstar.Oracle.FiniteSequent
public import Hstar.Oracle.GuardedDecoder

/-! # Finite programs with a locally decoded data interface
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Shallow DataTerms Reflection.Finite Sequent
local infixr:60 " ◆ " => Term.comp

/-- Changing the data operations leaves the logical operations unchanged. -/
@[instance_reducible] def rebase {V : Type} (b : Frame V) (z s f : V) : Frame V where
  b := ({ b.b with zero := z, inr := s } : Basis V).byFolds f
  layout := b.layout
  merge := b.merge
  drop := b.drop
  beta := b.beta

theorem rebase_logic {V : Type} [b : Frame V] {r : Cell V → Cell V → Prop}
    (c : Logic r) (z s f : V) : @Logic V (rebase b z s f) r :=
  @Logic.mk V (rebase b z s f) r
    (@Core.mk V (rebase b z s f) r c.refl c.trans c.pull c.left c.right
      c.pair c.fresh c.equation c.other) c.identity c.replace

theorem rebase_collection {V : Type} [b : Frame V] {r : Cell V → Cell V → Prop}
    {d : Cell V} (c : Collection r d) (z s f : V) :
    @Collection V (rebase b z s f) r d := by
  intro q
  have e : @agreement V (rebase b z s f) d q = agreement d q := by
    unfold agreement iffQuery bound arrow
    rfl
  rw [e]
  exact c q

/-- A separate type keeps two frames distinct. Application, composition,
pairing, binders and level operations are definitionally the same. -/
def Syntax (a : Alphabet) := Program (tags a)

variable (a : Alphabet)
local notation "U" => Syntax a

def term (t : Term) : U := code (tags a) t

instance frame : Frame (Syntax a) :=
  rebase (Finite.frame (tags a)) (term a a.z) (term a a.s) (term a a.fold)

local notation "B" => Sequent.basis (Syntax a)

theorem convert {x y : Term} (e : Equation a x y) : term a x = term a y :=
  (code_eq (tags a) x y).mpr (.extra e)

def machine : Guarded.Machine U where
  decoder := term a a.k
  right := term a .inr
  fold := term a a.fold
  iter := ⟨rfl,rfl,Frame.drop⟩
  seed := convert a .seed
  applyConst x y := Quotient.inductionOn₂ (s₁ := conversion (tags a))
    (s₂ := conversion (tags a)) x y fun f t => convert a (.applyConst f t)
  branch x y z := by
    unfold Syntax at x y z
    exact Quotient.inductionOn₃ x y z fun u v w => convert a (.branch u v w)
  unfoldFold f b x y := by
    unfold Syntax at f b x y
    induction f, b, x using Quotient.inductionOn₃ with
    | _ u v w =>
      exact Quotient.inductionOn y fun t => convert a (.unfoldFold u v w t)

/-- The recursive diagonal keeps the data guard at rank zero. -/
def domain : Cell U :=
  Cell.eq (term a (a.choose ◆ a.fixedTerm)) (B).ci

def conclusion {Γ : Power.Ctx} (p : Power.Pred Γ) :=
  (language (domain a)).translate p

end Hstar.Observation.Completion.Reflection.LocalData
