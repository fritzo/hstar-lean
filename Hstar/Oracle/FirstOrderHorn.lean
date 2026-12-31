module

import Mathlib.Basic.Countable.Basic
public import Hstar.Oracle.FirstOrderPrograms
import Hstar.Oracle.FirstOrderComplete
public import Hstar.Oracle.WorkAvailable
import Mathlib.Tactic.DeriveCountable

/-! # First-order consequences as unary Horn proofs

The input signature names no relation or function in the target. Each
formula compiles to a closed term using the same unranked assertion.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Formal (push pointwise first second)
open Sequent
open Delta (Plain code)
variable {n : Nat}

def syntaxOps : Ops Term := ⟨Term.app .k,Term.comp,pointwise⟩
def fresh (v : Fin n → Term) : Fin (n + 1) → Term :=
  Fin.cases first fun i => (v i).comp second

def Form.spell {n : Nat} (v : Fin n → Term) : Form n → Term
  | .eq x y => Flat.Spell.atom (x.run syntaxOps v) (y.run syntaxOps v)
  | .neg p => Flat.Spell.neg (p.spell v)
  | .meet p q => push (p.spell v) (q.spell v)
  | .all p => Flat.Spell.deny (Flat.Spell.neg (p.spell (fresh v)))

def Form.term (p : Form 0) := p.spell Fin.elim0

noncomputable section
open Flat (erase erase_eq erase_all erase_neg erase_meet)
open Work

deriving instance Countable for Term
deriving instance Countable for Flat.Shape

theorem countable : Countable (Cell Plain) := by
  have c : Countable Plain := by
    change Countable (Quotient _)
    infer_instance
  let f : Cell Plain → Flat.Shape × Plain := fun p => (p.rank,p.body)
  exact Function.Injective.countable (f := f) (by
    rintro ⟨a,b⟩ ⟨d,e⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

def lit (x : Term) : Plain := code x

theorem Exp.read (v : Fin n → Term) (x : Exp n) :
    x.run (sections FirstOrder.lit) (FirstOrder.lit ∘ v) = FirstOrder.lit (x.run syntaxOps v) := by
  induction x with
  | var | lit => rfl
  | post _ _ ih => rw [run,ih]; rfl
  | ap _ _ ih jh => rw [run,ih,jh]; rfl

theorem Form.erase_read (v : Fin n → Term) (p : Form n) :
    erase (p.read lit (lit ∘ v)) = code (p.spell v) := by
  induction p with
  | eq => erw [read,Exp.read,Exp.read,erase_eq]; rfl
  | neg _ ih => erw [read,erase_neg,ih]; rfl
  | meet _ _ ih jh => erw [read,erase_meet,ih,jh]; rfl
  | all p ih =>
    have h : extend (lit ∘ v) = lit ∘ fresh v := by
      funext i
      cases i using Fin.cases <;> rfl
    erw [read,erase_all,h,ih]
    rfl

def relation (s : Bundle) := Flat.entail (Flat.Raw.relation (available s))
variable {s : Bundle} {b : Bool} (i : core b ⊆ s)

include i
theorem proof_iff (v : Fin n → Term) (p q : Form n) :
    Proves s (seq (p.spell v) (q.spell v)) ↔
      relation s (p.read lit (lit ∘ v)) (q.read lit (lit ∘ v)) := by
  rw [entails i,relation,Flat.entail,Form.erase_read,Form.erase_read]

theorem deduce (v : Fin n → Term) {p q : Form n}
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A) (u : Fin n → A),
      p.holds o u → q.holds o u) :
    Proves s (seq (p.spell v) (q.spell v)) := by
  have := countable
  apply (proof_iff i _ _ _).mpr
  apply consequence lit (reads i).logic
  intro w u
  let _ : Nonempty w.Domain := ⟨w.name (.const (lit .k))⟩
  exact h _ u

end
end Hstar.Observation.Completion.Reflection.FirstOrder
