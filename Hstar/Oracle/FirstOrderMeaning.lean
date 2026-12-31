module

public import Hstar.Oracle.FirstOrderHorn
public import Hstar.Oracle.GraphEvaluation
public import Hstar.Oracle.WorkAdmit
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.WorkOrbit

/-! # Certification and export of first-order consequences -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open DataTerms (value value_comp value_app)
open Shallow.Basis (hd_pair tl_pair)
open Formal (first second)
open Sequent
variable {n : Nat}

def concrete : Ops Completion := ⟨value,fun t => app (value t),app⟩

def realize (v : Fin n → Term) (e : Completion) (i : Fin n) := app (value (v i)) e

theorem Exp.evaluate_at (x : Exp n) (v : Fin n → Term) (e : Completion) :
    app (value (x.run syntaxOps v)) e = x.run concrete (realize v e) := by
  induction x with
  | var => rfl
  | lit t => exact by change app (value (Term.k.app t)) e = value t; rw [value_app]; exact k_apply ..
  | post t x ih =>
    change app (value (t.comp (x.run syntaxOps v))) e = app (value t) _
    rw [value_comp,comp_apply,ih]
  | ap x y ih jh =>
    rw [run,run]
    exact (Direct.apply_at ..).trans (congrArg₂ app ih jh)

theorem Form.meaning (p : Form n) (v : Fin n → Term) :
    Direct.Expresses (p.spell v) (fun e => p.holds concrete (realize v e)) := by
  induction p with
  | eq x y =>
    apply (Direct.Expresses.atom _ _).change
    intro e
    rw [Exp.evaluate_at,Exp.evaluate_at,holds]
  | neg _ ih => exact (ih v).neg
  | meet _ _ ih jh => exact (ih v).meet (jh v)
  | all _ ih =>
    apply (ih (fresh v)).all.change
    intro e
    rw [holds]
    apply forall_congr'
    intro x
    have a : realize (fresh v) (pair x e) = Fin.cases x (realize v e) := by
      funext i
      cases i using Fin.cases with
      | zero => change app (value first) _ = x; rw [first_value,hd_pair]
      | succ i => exact Direct.tail_at _ _ _
    rw [a]

def Form.true (p : Form 0) {A : Type} (o : Ops A) := p.holds o Fin.elim0
def claim (p : Form 0) := seq Flat.Spell.top p.term
def fact (p : Form 0) := assume (claim p)
def theory (b : Bool) (p : Form 0) := core b ++ [fact p]
variable {s : Bundle} {b : Bool} {p q : Form 0}

theorem claim_iff : (claim p).True ↔ p.true concrete := by
  rw [claim,Form.term,(p.meaning _).valid]
  have h (e : Completion) : realize (Fin.elim0 : Fin 0 → Term) e = Fin.elim0 := by
    funext i; exact i.elim0
  simp only [h,forall_const]
  rfl

theorem certified : Certified (theory b p) ↔ p.true concrete := by
  refine ⟨fun h => claim_iff.mp (h _ (List.mem_append_right _ (.head _)) (fun _ => .k)
    trivial),fun h => (core_certified b).append ?_⟩
  exact certified_cons (fun _ _ => claim_iff.mpr h) Work.nil

theorem core_in (b : Bool) (p : Form 0) : core b ⊆ theory b p :=
  fun _ h => List.mem_append_left _ h

theorem fact_in (b : Bool) (p : Form 0) : fact p ∈ theory b p :=
  List.mem_append_right _ (.head _)

variable (d : core b ⊆ s)
include d
local notation "T" => trivialQ Delta.Plain

theorem claim_read (p : Form 0) :
    Proves s (claim p) ↔ relation s T (p.read lit (lit ∘ Fin.elim0)) := by
  erw [claim,entails d,relation,Flat.entail,Form.erase_read,trivialQ,Flat.erase_eq (U := Delta.Program)]
  rfl

theorem derive (a : Proves s (claim p))
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o → q.true o) :
    Proves s (claim q) := by
  have c : Logic (relation s) := (reads d).logic
  apply (claim_read d _).mpr
  apply c.trans ((claim_read d _).mp a)
  apply (proof_iff d _ _ _).mp
  apply deduce d
  intro A _ o u
  rw [show u = Fin.elim0 by funext i; exact i.elim0]
  exact h o

theorem transfer (m : fact p ∈ s)
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o → q.true o) :
    Proves s (claim q) :=
  derive d (.fire m (fun _ => .k) (fun _ e => nomatch e)) h

theorem exportEq (a : Proves s (claim p)) (x y : Term)
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o → ∀ z, o.post x z = o.post y z) :
    Proves s (.eq x y) := by
  have c : Logic (relation s) := (reads d).logic
  have k : Proves s (claim (.all (.eq (.post x (.var 0)) (.post y (.var 0))))) :=
    derive d a fun o j => h o j
  have j := c.atTerm ((claim_read d _).mp k) (basis Delta.Plain).i
  rw [Form.plug] at j
  change relation s T (Cell.eq ((basis Delta.Plain).dot (lit x) (basis Delta.Plain).i)
    ((basis Delta.Plain).dot (lit y) (basis Delta.Plain).i)) at j
  rw [(basis Delta.Plain).right,(basis Delta.Plain).right] at j
  erw [relation,Flat.entail,trivialQ,Flat.erase_eq (U := Delta.Program),
    Flat.erase_eq (U := Delta.Program)] at j
  rw [← equality_exchange d,entails d]
  exact j

end Hstar.Observation.Completion.Reflection.FirstOrder
