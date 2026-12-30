module

public import Hstar.Oracle.WorkRuleCompiler
import Hstar.Oracle.WorkBridge
import Hstar.Oracle.CompletedOrder

/-! # Exact denotation of a law certificate over arbitrary completed programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Flat
open DataTerms (value value_comp)
open Shallow.Basis (hd_pair tl_pair)
local notation "E" => Expr ℕ

def env : ℕ → (ℕ → Completion) → Completion
  | 0, _ => value .identity
  | n + 1, σ => pair (σ 0) (env n fun i => σ (i + 1))

def valuation (x : Completion) (i : ℕ) := app (value (slot i)) x

def interpret (σ : ℕ → Completion) : E → Completion
  | .var i => σ i
  | .const t => value t
  | .app f x => app (interpret σ f) (interpret σ x)

theorem lookup_at (σ : ℕ → Completion) (i n : ℕ) (h : i < n) :
    valuation (env n σ) i = σ i := by
  unfold valuation
  induction i generalizing n σ with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [slot,env,first_value,hd_pair]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [slot,env,value_comp,comp_apply,second_value,tl_pair]
      exact ih _ n (by omega)

theorem environment (e : E) (σ : ℕ → Completion) {n : ℕ} (h : Alias.width e ≤ n) :
    interpret (valuation (env n σ)) e = interpret σ e := by
  induction e with
  | var i => exact lookup_at σ i n h
  | const => rfl
  | app f x l r =>
    rw [Alias.width,max_le_iff] at h
    exact congrArg₂ app (l h.1) (r h.2)

theorem evaluated (e : E) (x : Completion) :
    app (value (point e)) x = interpret (valuation x) e := by
  induction e with
  | var => rfl
  | const t => exact constant_at t x
  | app f y l r => rw [point,Merge.point_at,l,r,interpret]

namespace Atom

def signed (b : Bool) (p : Prop) := if b then ¬ p else p
def meaning (σ : ℕ → Completion) (a : Atom) :=
  signed a.parts.1 (interpret σ a.parts.2.1 = interpret σ a.parts.2.2)

theorem bounded (a : Atom) (σ : ℕ → Completion) {n : ℕ} (h : a.width ≤ n) :
    a.meaning (valuation (env n σ)) = a.meaning σ := by
  obtain ⟨l,r⟩ := max_le_iff.mp h
  rw [meaning,meaning,environment _ _ l,environment _ _ r]

theorem decode (a : Atom) : Form (value a.body) ∧
    ∀ x, Flat.Holds (value a.body) x ↔ a.meaning (valuation x) := by
  let d := Spell.atom (point a.parts.2.1) (point a.parts.2.2)
  have h : Form (value d) := by rw [show d = Spell.atom _ _ from rfl,atom_value]; exact Form.atom _ _
  have j (x) : Flat.Holds (value d) x ↔
      interpret (valuation x) a.parts.2.1 = interpret (valuation x) a.parts.2.2 := by
    rw [show d = Spell.atom _ _ from rfl,atom_value,holds_atom,evaluated,evaluated]
  change Form (value (sign a.parts.1 d)) ∧ _
  cases b : a.parts.1
  · refine ⟨h,fun x => ?_⟩
    rw [body,b,meaning,b]
    exact j x
  refine ⟨?_,fun x => ?_⟩
  · change Form (value (Spell.neg d))
    rw [neg_value]
    exact h.neg
  rw [body,b,meaning,b]
  change Flat.Holds (value (Spell.neg d)) x ↔ ¬ _
  rw [neg_value,holds_neg h,j]

end Atom

namespace Law
def valid (c : Law) := ∀ σ : ℕ → Completion,
  c.inputs.Forall (Atom.meaning σ) → c.output.meaning σ

private theorem cons_iff (a : Atom) (l : List Atom) (σ) :
    (a :: l).Forall (Atom.meaning σ) ↔ a.meaning σ ∧ l.Forall (Atom.meaning σ) := by
  simp only [List.forall_iff_forall_mem,List.forall_mem_cons]

theorem context_truth (l : List Atom) : Form (value (context l)) ∧
    ∀ x, Flat.Holds (value (context l)) x ↔ l.Forall (Atom.meaning (valuation x)) := by
  induction l with
  | nil => exact ⟨true_top.1,fun x => ⟨fun _ => trivial,fun _ => true_top.2 x⟩⟩
  | cons a l h =>
    rw [context,Finite.value_push]
    exact ⟨a.decode.1.push h.1,fun x => (holds_push ..).trans
      ((and_congr (a.decode.2 x) (h.2 x)).trans (cons_iff ..).symm)⟩

theorem recover (l : List Atom) (σ : ℕ → Completion) {n : ℕ} (h : size l ≤ n) :
    l.Forall (Atom.meaning (valuation (env n σ))) ↔ l.Forall (Atom.meaning σ) := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    obtain ⟨j,k⟩ := max_le_iff.mp h
    rw [cons_iff,cons_iff]
    exact and_congr (iff_of_eq (a.bounded σ j)) (ih k)

/-- A single finite formula expresses the rule at every completed assignment. -/
theorem exact_meaning (c : Law) : c.certificate.True ↔ c.valid := by
  rw [certificate,seq_iff]
  have u := context_truth c.inputs
  have v := c.output.decode
  constructor
  · intro d σ p
    let n := max (size c.inputs) c.output.width
    have a := (recover c.inputs σ (n := n) (le_max_left ..)).mpr p
    have e := (v.2 (env n σ)).mp (d.2.2 _ ((u.2 _).mpr a))
    rwa [c.output.bounded σ (le_max_right ..)] at e
  exact fun d => ⟨u.1,v.1,fun x p => (v.2 x).mpr (d _ ((u.2 x).mp p))⟩

end Law
end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
