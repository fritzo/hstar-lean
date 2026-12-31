module

public import Aesop.BuiltinRules
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.ToAdditive
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Bound.Init

/-! # Residual functions of a machine producing one output per input -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy

abbrev Word := List Bool

def residual (f : Word → Word) (u v : Word) := (f (u ++ v)).drop u.length

def Causal (f : Word → Word) :=
  (∀ u, (f u).length = u.length) ∧ ∀ u v, f (u ++ v) = f u ++ residual f u v

def States (f : Word → Word) := Set.range (residual f)

structure Machine (σ : Type) where
  step : σ → Bool → σ
  out : σ → Bool → Bool

variable {σ : Type}

namespace Machine

variable (m : Machine σ)

def run (q : σ) : Word → Word
  | [] => []
  | b :: l => m.out q b :: run (m.step q b) l

theorem length (q : σ) (l : Word) : (m.run q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => rw [run,List.length_cons,ih,List.length_cons]

def after (q : σ) : Word → σ
  | [] => q
  | b :: l => after (m.step q b) l

theorem split (q : σ) (u v : Word) :
    m.run q (u ++ v) = m.run q u ++ m.run (m.after q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,run,run,after,ih,List.cons_append]

theorem remaining (q : σ) (u : Word) :
    residual (m.run q) u = m.run (m.after q u) := by
  funext v
  rw [residual,split]
  conv => lhs; arg 1; rw [← length m q u]
  exact List.drop_left

theorem causal (q : σ) : Causal (m.run q) :=
  ⟨length m q,fun u v => by rw [remaining,split]⟩

theorem covers (q : σ) : States (m.run q) ⊆ Set.range m.run := by
  rintro _ ⟨u,rfl⟩
  exact ⟨_,(m.remaining q u).symm⟩

theorem finite [Finite σ] (q : σ) : (States (m.run q)).Finite :=
  (Set.finite_range m.run).subset (m.covers q)

end Machine

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
