module

public import Hstar.KernelRun.Erase
public import Hstar.KernelRun.Index
public import Hstar.KernelRun.Check
import Hstar.KernelRun.Stack

/-! # One finite program presents the least model of any tree Horn theory -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open KernelQuote
open Observation.Completion (embed)
namespace Horn
variable {s : Theory}

theorem compare {l : List Task} {w : QuotedTree} (x : QuotedTree)
    (h : (loop s).Accepts (state l w)) :
    (loop s).Accepts (state (.same x x :: l) w) := by
  induction x generalizing l with
  | leaf => exact .more (equal_leaf ..) h
  | node a b i j => exact .more (equal_nodes ..) (i (j h))

def Solves (s : Theory) (g : QuotedTree) :=
  ∀ l w, (loop s).Accepts (state l w) →
    ∃ u, (loop s).Accepts (state (.prove g :: l) u)

theorem solve_list {x : QuotedTree} {r : List Reg}
    (i : ∀ a ∈ r, Solves s (Reg.get x a)) (l : List Task) (w : QuotedTree)
    (h : (loop s).Accepts (state l w)) :
    ∃ u, (loop s).Accepts (state ((r.map fun a => Task.prove (Reg.get x a)) ++ l) u) := by
  induction r with
  | nil => exact ⟨_,h⟩
  | cons a r ih =>
    obtain ⟨u,k⟩ := ih (fun b m => i b (.tail _ m))
    exact i a (.head _) _ u k

theorem solves {g : QuotedTree} (d : Derives s g) : Solves s g := by
  induction d with
  | @fire c m x _ i =>
    intro l w h
    obtain ⟨u,k⟩ := solve_list i l w h
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp m
    refine ⟨push n x u,.more ?_ (compare (Reg.get x c.output) k)⟩
    rw [push,prove_step,left,number_nat,e]
    rfl

theorem complete (s : Theory) (g : QuotedTree) :
    (∃ w, (checker s).Accepts (.node g w)) ↔ Derives s g := by
  constructor
  · rintro ⟨w,h⟩
    exact sound h
  intro h
  exact solves h [] .leaf (.stop rfl)

def db (s : Theory) := Archive.forget (Archive.index (checker s).program)

theorem model (s : Theory) : embed (val (db s)) = row (Derives s) := by
  rw [db,Archive.forget_value,Archive.exact_index (Archive.machine _),Archive.erase_row]
  exact (same ..).mpr (complete s)

variable {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
include i j

theorem reflect (s : Theory) (g : QuotedTree) :
    Proves b (.nle (ExprQuotient.matchTerm g ▹ db s) BOT) ↔ Derives s g :=
  derive_member i j g (model s)

theorem proof_search (s : Theory) (g : QuotedTree) :
    Proves b (.nle (search (checker s).check ▹ Term.quoteTree g) BOT) ↔ Derives s g :=
  ((checker s).prove i j g).trans (complete s g)

end Horn

end Hstar.KernelRun
