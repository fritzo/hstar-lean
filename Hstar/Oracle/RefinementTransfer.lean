module

public import Hstar.Oracle.RefinementLogic

/-! # Proof equivalence of refinements and first-order queries

In every extension retaining the arithmetic core and wiring, an arbitrary
closed first-order claim is provable exactly when the identity program
checks at the translated refinement. The reverse direction is checked
in the same formal calculus. No completeness for the intended model is used.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Ty
local notation "I" => Term.identity
local notation "U" => Finite.unc
local infixr:50 " ⇛ " => Ty.arr

def ofForm : {n : ℕ} → (Fin n → Term) → Form n → Ty
  | _, v, .eq x y => equal (x.run syntaxOps v) (y.run syntaxOps v)
  | _, v, .neg p => (ofForm v p).compl
  | _, v, .meet p q => (ofForm v p).both (ofForm v q)
  | _, v, .all p => any.every (ofForm (fresh v) p)

def sentence (p : Form 0) := ofForm Fin.elim0 p

variable (m : Interprets o s)
include m

theorem eval (v : Fin n → Term) (e : A) (x : Exp n) :
    o.post (x.run syntaxOps v) e = x.run o (fun i => o.post (v i) e) := by
  induction x with
  | var => rfl
  | lit t => exact m.const t e
  | post t x h => exact (m.dot ..).trans (congrArg _ h)
  | ap f g h k => exact (m.sub ..).trans (congrArg₂ _ h k)

variable (d : core b ⊆ s)
include d

theorem update (v : Fin n → Term) (x e : A) :
    (fun i => o.post (fresh v i) (couple o x e)) =
      Fin.cases x (fun i => o.post (v i) e) := by
  funext i
  cases i using Fin.cases with
  | zero => exact m.couple_first d x e
  | succ i =>
    change o.post (v i ◆ second) _ = o.post (v i) e
    rw [m.dot,m.couple_second d]

theorem ofForm_iff (v : Fin n → Term) (p : Form n) (e : A) :
    Has o (ofForm v p) e ↔ p.holds o (fun i => o.post (v i) e) := by
  induction p generalizing e with
  | eq => rw [ofForm,equal_iff m d,eval m,eval m,Form.holds]
  | neg p h => rw [ofForm,compl_iff m d,h,Form.holds]
  | meet p q h k => rw [ofForm,both_iff m d,h,k,Form.holds]
  | all p h =>
    rw [ofForm,all_iff m d,Form.holds]
    exact forall_congr' fun y => by rw [h,update m d]

theorem sentence_iff (p : Form 0) (x : A) : Has o (sentence p) x ↔ p.true o := by
  rw [sentence,ofForm_iff m d]
  rw [show (fun i => o.post (Fin.elim0 i) x) = (Fin.elim0 : Fin 0 → A) by
    funext i; exact i.elim0]
  rfl

end Ty

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

/-- The target term is arbitrary. The judgment ignores its inhabitant. Selecting identity makes the translation canonical. -/
theorem Ty.transfer (p : Form 0) (t : Term) :
    Proves s ((Ty.sentence p).judge t) ↔ Proves s (claim p) := by
  rw [Ty.judge_iff d j]
  refine ⟨fun h => by_models d j fun m => (Ty.sentence_iff m d p _).mp (h m),?_⟩
  intro h A _ o m
  exact (Ty.sentence_iff m d _ _).mpr (m.proof h)

theorem Ty.sub_transfer (p q : Form 0) :
    Proves s ((Ty.sentence p).sub (Ty.sentence q)) ↔ Proves s (claim (p.imp q)) := by
  rw [Ty.sub_iff d j]
  constructor
  · intro h
    apply by_models d j
    intro A _ o m
    apply (Form.holds_imp ..).mpr
    let e := o.const .identity
    exact fun u => (Ty.sentence_iff m d q e).mp (h m e ((Ty.sentence_iff m d p e).mpr u))
  intro h A _ o m x
  rw [Ty.sentence_iff m d,Ty.sentence_iff m d]
  exact (Form.holds_imp ..).mp (m.proof h)

end Hstar.Observation.Completion.Reflection.FirstOrder
