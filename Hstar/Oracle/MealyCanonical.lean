module

public import Hstar.Oracle.MealyResidual
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # Canonical states for a causal operation and the exact boundary of finite memory -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy

variable {f : Word → Word}

theorem residual_add (f : Word → Word) (u v : Word) :
    residual (residual f u) v = residual f (u ++ v) := by
  funext w
  simp only [residual, List.drop_drop, List.append_assoc, List.length_append]

theorem residual_causal (h : Causal f) (u : Word) : Causal (residual f u) := by
  constructor
  · intro v
    simp [residual,h.1]
  intro v w
  rw [residual_add]
  apply List.append_cancel_left (as := f u)
  conv => rhs; rw [← List.append_assoc, ← h.2, ← h.2, List.append_assoc]
  rw [← h.2]

def start (f : Word → Word) : States f := ⟨f,[],by funext v; simp [residual]⟩

def canonical (f : Word → Word) : Machine (States f) where
  step q b := ⟨residual q.val [b],by
    obtain ⟨u,e⟩ := q.property
    exact ⟨u ++ [b],by rw [← e,residual_add]⟩⟩
  out q b := (q.val [b]).headD false

theorem first (h : Causal f) (b : Bool) (l : Word) :
    f (b :: l) = (f [b]).headD false :: residual f [b] l := by
  have e := h.2 [b] l
  have k := h.1 [b]
  rw [List.singleton_append] at e
  rw [e]
  cases v : f [b] with
  | nil => simp [v] at k
  | cons a xs =>
    have z : xs = [] := by simpa [v] using k
    rw [z]
    rfl

theorem canonical_run (h : Causal f) (q : States f) :
    (canonical f).run q = q.val := by
  funext l
  induction l generalizing q with
  | nil =>
    obtain ⟨u,e⟩ := q.property
    rw [Machine.run,← e]
    exact (List.eq_nil_of_length_eq_zero ((residual_causal h u).1 [])).symm
  | cons b l ih =>
    have j : Causal q.val := by
      obtain ⟨u,e⟩ := q.property
      rw [← e]
      exact residual_causal h u
    rw [Machine.run, ih, first j]
    rfl

theorem characterization :
    (∃ (σ : Type) (_ : Finite σ) (m : Machine σ) (q : σ), m.run q = f) ↔
      Causal f ∧ (States f).Finite := by
  constructor
  · rintro ⟨σ,inst,m,q,rfl⟩
    exact ⟨m.causal q,m.finite q⟩
  rintro ⟨h,t⟩
  exact ⟨States f,t.to_subtype,canonical f,start f,canonical_run h (start f)⟩

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
