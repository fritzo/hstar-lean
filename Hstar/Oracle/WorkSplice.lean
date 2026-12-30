module

public import Hstar.Oracle.WorkAlias
import Hstar.Oracle.WorkAvailable
public import Hstar.Oracle.WorkLogic
import Hstar.Oracle.WorkCancelTransfer

/-! # Converting proof keys under the fixed background equations
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Alias
open Hstar.Algebra Flat UnaryHorn
open Delta (code red)
local infixl:70 " ▹ " => Term.app
local notation "E" => Expr ℕ
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
open Loop.Ground (scott conversion scott_decoder)

def background := (Leibniz.extend []).map raw
def list (b : Bool) := (FoldPair.core b Annihilator.collectRule ++ [Double.separation]).map Mixed.plain

theorem unpack (b : Bool) : core b = background ++ (list b).map raw := by
  simp [core,background,FoldPair.vanish,list,Leibniz.extend,List.append_assoc]

theorem basic {s : Bundle} (h : background ⊆ s) {x y : Term} (e : code x = code y) :
    Proves s (.eq x y) := by
  apply of_mixed h (f := .eq x y)
  apply (FoldPair.write _ _).mpr
  have u : Congruence (Mixed.library []).equalities x y := (conversion scott_decoder ..).mp e
  exact (Mixed.of_equation (l := Mixed.library []) u).weaken
    (List.subset_cons_of_subset _ (List.Subset.refl _))

abbrev Policy := E → Option Bool
def key (a : Policy) (p : E) (σ : ℕ → Term) :=
  match a p with
  | none => p.eval σ
  | some f => spell f p σ

def entry (a : Policy) (σ : ℕ → Term) : Mixed.Pattern → Claim
  | .fact _ p => proves (key a p σ)
  | .eq x y => .eq (x.eval σ) (y.eval σ)

def row (a : Policy) (c : Mixed.Rule) : Family := fun σ =>
  ⟨c.inputs.map (entry a σ),entry a σ c.output⟩

def rows (a : Mixed.Rule → Policy) (b : Bool) :=
  (list b).map fun c => row (a c) c

def theory (a : Mixed.Rule → Policy) (b : Bool) := background ++ rows a b

theorem same (a : Policy) (p : E) (σ : ℕ → Term) :
    code (key a p σ) = code (p.eval σ) := by
  unfold key
  split
  · rfl
  exact convert _ _ _

theorem exchange {s : Bundle} (h : background ⊆ s) (a : Policy) (σ : ℕ → Term)
    (p : Mixed.Pattern) :
    Proves s (entry a σ p) ↔ Proves s (inject (Mixed.instanceAt σ p)) := by
  cases p with
  | eq => exact Iff.rfl
  | fact _ p =>
    have e := basic h (same a p σ)
    exact ⟨fun i => .yes i e,fun i => .yes i (.symm e)⟩

theorem inline (a : Policy) (σ : ℕ → Term) (p : Mixed.Pattern) :
    (entry a σ p).True ↔ (inject (Mixed.instanceAt σ p)).True := by
  cases p with
  | eq => exact Iff.rfl
  | fact _ p =>
    have e : DataTerms.value (key a p σ) = DataTerms.value (p.eval σ) :=
      (equations (List.Subset.refl (core false)) (same a p σ)).sound (core_certified false)
    change Exchange.meaning (DataTerms.value _) ↔ Exchange.meaning (DataTerms.value _)
    rw [e]

end Alias

end Hstar.Observation.Completion.Reflection.Work
