module

public import Hstar.Oracle.FormalQuery
import Hstar.Oracle.FiniteReflection
import Hstar.Oracle.FormalProof
import Hstar.Oracle.RankedRules

/-! # The proof compiler with finite parameters

The closed calculus cannot derive absurdity at a split presentation.
Tree spines supply a family of such presentations with arbitrary fixed
parameters. A constant constructor explains why a presentation check
is needed before using the rules.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Formal
open Shallow Generation DataTerms
open Cut.OpenModel (FiniteTerm)
open Power (Ctx Pred)
local infixl:70 " ▹ " => Term.app

variable (z s k : Program)
local notation "L" => language z s k

theorem program_finite (u : Program) : FiniteTerm (run u) :=
  Quotient.inductionOn u fun t => ⟨t,rfl⟩

theorem eval_finite (p : Layout) : FiniteTerm (p.eval z s k).body := by
  induction p with
  | eq x y => exact finitePrograms.push (program_finite x) (program_finite y)
  | imp _ _ i j => exact finite_imp i j
  | meet _ _ i j => exact finite_meet i j
  | bind a p i =>
    cases a with
    | num => exact finite_over i (finitePrograms.enumeration (program_finite z) (program_finite s))
    | sets => exact finite_all i

theorem consistent (h : Splits (run z) (run s) (run k)) :
    IsEmpty (Proof L (fold k) Unrestricted [] (L).absurd) := by
  constructor
  intro d
  have bad := sound h d (e := run z) (by rw [Fits]; trivial)
  have eq : (L).absurd.eval z s k = (ranked (run z) (run s) (run k)).absurd := by
    simp only [Language.absurd,eq_at,ap_at,k_at,bot_at,top_at]
  rw [eq] at bad
  exact absurd_at _ _ _ _ bad

variable {Γ : Ctx} {p : Pred Γ}

theorem full_translation (d : Power.Deriv .full p) :
    Nonempty (Proof L (fold k) Unrestricted Γ ((L).translate p)) ∧
      ((L).translate p).eval z s k = lower (run z) (run s) (run k) p :=
  ⟨⟨compile z s k d⟩,exact_output z s k p⟩

theorem arithmetic_translation (d : Power.Deriv .arithmetic p) :
    Nonempty (Proof L (fold k) (ByTable L (fold k)) Γ ((L).translate p)) ∧
      ((L).translate p).eval z s k = lower (run z) (run s) (run k) p :=
  ⟨⟨arithmetic z s k d⟩,exact_output z s k p⟩

def treeSeed (a : Term) := code (Term.inl ▹ a)
def treeStep (l : Term) := code ((Term.comp (Term.b ▹ Term.k) Term.pair) ▹ l)
def decoder := code (DataTerms.cases (Term.k ▹ Term.k) (Term.k ▹ Term.inr))

theorem tree_split (a l : Term) :
    Splits (run (treeSeed a)) (run (treeStep l)) (run decoder) := by
  change Splits (value (Term.inl ▹ a)) (value ((Term.comp (Term.b ▹ Term.k) Term.pair) ▹ l))
    (value (DataTerms.cases (Term.k ▹ Term.k) (Term.k ▹ Term.inr)))
  simp only [DataTerms.cases,value_comp,value_app]
  exact Splits.tree (value a) (value l)

theorem tree_consistent (a l : Term) :
    IsEmpty (Proof (language (treeSeed a) (treeStep l) decoder) (fold decoder)
      Unrestricted [] (language (treeSeed a) (treeStep l) decoder).absurd) :=
  consistent _ _ _ (tree_split a l)

theorem constant_failure :
    let d := language z (ap (code .k) z) k
    Nonempty (Proof d (fold k) Unrestricted [] d.absurd) := by
  let b := basis z (ap (code .k) z) k
  let d := language z (ap (code .k) z) k
  have e : b.succT b.i = b.zeroT := b.right b.inr
  have h : Proof d (fold k) Unrestricted [] (d.neg (d.eq (b.succT b.i) b.zeroT)) :=
    .apart b.i
  rw [e] at h
  exact ⟨.mp h (.refl b.zeroT)⟩

end Hstar.Observation.Completion.Reflection.Formal
