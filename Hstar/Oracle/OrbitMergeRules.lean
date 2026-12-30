module

public import Hstar.Oracle.OrbitMergeAdmit
public import Hstar.Oracle.MixedExchange
import Hstar.Oracle.OrbitMergeExact

/-! # Two certified shortcuts for equality on the generated carrier
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Exchange
open Mixed
open Loop.Ground (scott)
open Loop (tape)
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "R" => c (tape scott)
local infixl:70 " ▹ " => Expr.app

def onData := Raw.seq (c (Spell.guard scott .num)) (Raw.atom (v 0) (v 1))
def mergeData : Pattern := .eq (R ▹ v 0) (R ▹ v 1)
def shortcuts : List Rule := [⟨[onData],mergeData⟩,⟨[mergeData],onData⟩]

theorem admit {r : List Rule} (i : rules ⊆ r) : ∀ u ∈ shortcuts, Admits r u := by
  intro u m
  simp only [shortcuts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · intro σ d
    exact (orbit i (σ 0) (σ 1)).mp (d _ (.head _))
  intro σ d
  exact (orbit i (σ 0) (σ 1)).mpr (d _ (.head _))

theorem shortcuts_iff {r : List Rule} (i : rules ⊆ r) (p : Fact) :
    Derives (shortcuts ++ r) p ↔ Derives r p :=
  append_iff (admit i)

end Exchange

end Flat

end Hstar.Observation.Completion.Reflection
