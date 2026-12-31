module

public import Hstar.Oracle.MealyResidual
public import Hstar.Oracle.BitStreams
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.LeanVectorArrows

/-! # One finite fold for every length of a vector machine with program state -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "C" => Term.c
local notation "S" => Term.s
local notation "L" => (Term.app Term.c Term.b)

open StreamOrder (bit bit_at)
variable {σ : Type} {m : Machine σ}

structure Implementation (m : Machine σ) where
  code : σ → Term
  next : Bool → Term
  emit : Bool → Term
  move (q : σ) (b : Bool) : value (next b) •ₐ value (code q) = value (code (m.step q b))
  read (q : σ) (b : Bool) : value (emit b) •ₐ value (code q) = bit (m.out q b)

def asArrow (f : Word → Word) (h : Causal f) : Arrow Bool Bool :=
  fun _ v => ⟨(f v.toList).toArray, by rw [List.size_toArray,h.1,Vector.length_toList]⟩

def frame (emit next : Bool → Term) (b : Bool) := (S ▹ (cons ◆ emit b)) ◆ (L ▹ next b)

def feed (emit next : Bool → Term) := eval (frame emit next false) ◆ eval (frame emit next true)

def scan (emit next : Bool → Term) := C ▹ fold (K ▹ K) (feed emit next)

theorem transition (emit next : Bool → Term) (b : Bool) (r q : Completion) :
    value (feed emit next) •ₐ bit b •ₐ r •ₐ q =
      put (value (emit b) •ₐ q) (r •ₐ (value (next b) •ₐ q)) := by
  have e : value (feed emit next) •ₐ bit b = value (frame emit next b) := by
    rw [feed,value_comp,comp_apply,eval_at,eval_at,bit_at]
    cases b <;> rfl
  rw [e,frame,value_comp,comp_apply,value_app,value_app,value_app,vs,value_comp,comp_apply,vc,vb]
  rfl

theorem scan_nil (emit next : Bool → Term) (q : Completion) :
    value (scan emit next) •ₐ q •ₐ value K = value K := by
  rw [scan,value_app,vc,empty,value_app,vk]

theorem scan_cons (emit next : Bool → Term) (q : Completion) (b : Bool) (t : Completion) :
    value (scan emit next) •ₐ q •ₐ put (bit b) t =
      put (value (emit b) •ₐ q) (value (scan emit next) •ₐ (value (next b) •ₐ q) •ₐ t) := by
  rw [scan,value_app,vc,full,transition,vc]

namespace Implementation

variable (p : Implementation m)

def program (q : σ) := K ▹ (scan p.emit p.next ▹ p.code q)

theorem loop_at (q : σ) (l : Word) :
    value (scan p.emit p.next) •ₐ value (p.code q) •ₐ encode (l.map bit) =
      encode ((m.run q l).map bit) := by
  induction l generalizing q with
  | nil => rw [List.map_nil,encode,scan_nil,Machine.run,List.map_nil,encode]
  | cons b l ih =>
    rw [List.map_cons,encode,scan_cons,p.read,p.move,ih,Machine.run,List.map_cons,encode]

theorem correct (q : σ) :
    Runs bit bit (value (p.program q)) (asArrow (m.run q) (m.causal q)) := by
  intro n v
  rw [program,value_app,vk,value_app,name,p.loop_at,name,asArrow]
  simp

end Implementation

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
