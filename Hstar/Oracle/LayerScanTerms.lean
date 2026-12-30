module

public import Hstar.Oracle.LayerScanProduct
public import Hstar.Oracle.LayerShape
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.LayerScan

/-! # Finite callback transformers for all polynomial shapes
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Generation.Layer
open Samples DataTerms
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "S" => embed (Algebra.denote Term.s)
local notation "PR" => embed (Algebra.denote Term.pair)
local notation "K" => embed (Algebra.denote Term.k)

def atPoint (x : Term) := Term.k ▹ (Term.k ◆ (Term.c ▹ Term.identity ▹ x))

def choices (a b : Term) :=
  let l := shift (shift .inl) ◆ a
  let r := shift (shift .inr) ◆ b
  Term.s ▹ (Term.s ◆ (Term.b ▹ Term.pair) ◆ l) ▹ r

def tensors (a b : Term) := (Term.b ▹ (Term.c ▹ Term.identity)) ◆ pairs a b

theorem value_choices (a b : Term) (e : Completion) :
    app (value (choices a b)) e = choice (app (value a) e) (app (value b) e) := by
  simp only [choices,shift,value_app,value_comp]
  change app (app (app S _) _) _ = _
  simp only [subs_apply,comp_apply,show value .c = embed (Algebra.denote Term.c) from rfl,
    tran_apply]
  rfl

theorem value_tensors (a b : Term) (e : Completion) :
    app (value (tensors a b)) e = tensor (app (value a) e) (app (value b) e) := by
  rw [tensors,value_comp,comp_apply,value_pairs,value_app,value_app]
  rfl

variable {F G : Family} {a b : Term}

theorem choice_positive (l : Positive (value a)) (r : Positive (value b)) :
    Positive (value (choices a b)) := by
  intro p q d
  rw [value_choices,value_choices]
  exact choice_uses (l d) (r d)

theorem tensor_positive (l : Positive (value a)) (r : Positive (value b)) :
    Positive (value (tensors a b)) := by
  intro p q d
  rw [value_tensors,value_tensors]
  exact tensor_uses (l d) (r d)

theorem traverses_id : Traverses id (value .identity) where
  support _ _ h := by rwa [show value .identity = I from rfl,identity_apply]
  keep _ _ h := by rwa [show value .identity = I from rfl,identity_apply]

theorem traverses_point (x : Term) : Traverses (fun _ => {value x}) (value (atPoint x)) := by
  have at_x (r f : Completion) :
      app (app (value (atPoint x)) r) f = app K (app f (value x)) := by
    simp only [atPoint,value_app,value_comp,show value .k = K from rfl,k_apply,comp_apply]
    rw [← box_at (value x) f]
    rfl
  constructor
  · intro _ _ _ f g d
    rw [at_x,at_x]
    exact app_mono le_rfl (d _ rfl)
  rintro _ _ _ _ rfl
  apply domain_iff.mpr
  intro f
  rw [at_x,k_apply]

theorem Traverses.sum (l : Traverses F (value a)) (r : Traverses G (value b)) :
    Traverses (sum F G) (value (choices a b)) where
  support _ _ d := by rw [value_choices]; exact choice_support (l.support d) (r.support d)
  keep _ _ d := by rw [value_choices]; exact choice_keep (l.keep d) (r.keep d)

theorem Traverses.prod (l : Traverses F (value a)) (r : Traverses G (value b)) :
    Traverses (product F G) (value (tensors a b)) where
  support _ _ d := by rw [value_tensors]; exact tensor_support (l.support d) (r.support d)
  keep _ _ d := by rw [value_tensors]; exact tensor_keep (l.keep d) (r.keep d)

namespace Shape

def callback : Shape → Term
  | .atom z => atPoint z
  | .slot => .identity
  | .either a b => choices a.callback b.callback
  | .both a b => tensors a.callback b.callback

theorem traverses (a : Shape) : Traverses a.layer (value a.callback) := by
  induction a with
  | atom z => exact traverses_point z
  | slot => exact traverses_id
  | either _ _ l r => exact l.sum r
  | both _ _ l r => exact l.prod r

end Shape

end Generation.Layer

end Hstar.Observation.Completion
