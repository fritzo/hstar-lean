module

import Hstar.KernelRun.Stack
public import Hstar.KernelRun.Check
import Hstar.KernelRun.Compiler

/-! # Direct evaluation of proof streams without executing individual comparison steps -/

@[expose] public section
namespace Hstar.KernelRun

namespace Horn

/-- The same proof stream as the machine, with structural equality performed in one step. -/
def verify (s : Theory) : List QuotedTree → QuotedTree → Bool
  | [], .leaf => true
  | [], .node .. | _ :: _, .leaf => false
  | g :: l, .node u w =>
    match s[number (left u)]? with
    | none => false
    | some c =>
      let x := right u
      decide (g = Reg.get x c.output) &&
        verify s (c.inputs.map (Reg.get x) ++ l) w

variable {s : Theory} {l : List Task} {w : QuotedTree}

theorem resume_iff {x y : QuotedTree} (h : Block.step x (loop s) = .resume y) :
    (loop s).Accepts x ↔ (loop s).Accepts y := by
  refine ⟨fun d => ?_,.more h⟩
  cases d with
  | stop e => rw [h] at e; contradiction
  | more e k => rw [h] at e; cases e; exact k

theorem reject {x : QuotedTree} (h : Block.step x (loop s) = .reject) :
    ¬ (loop s).Accepts x := by
  intro d
  cases d <;> replace h := h.symm <;> grind

theorem compare_iff (x y : QuotedTree) :
    (loop s).Accepts (state (.same x y :: l) w) ↔ x = y ∧ (loop s).Accepts (state l w) := by
  refine ⟨fun d => ?_,by rintro ⟨rfl,h⟩; exact compare _ h⟩
  have e : x = y := (good_cons.mp (stack_sound d)).1
  subst y
  refine ⟨rfl,?_⟩
  induction x generalizing l with
  | leaf => exact (resume_iff (equal_leaf ..)).mp d
  | node a b i j => exact j (i ((resume_iff (equal_nodes ..)).mp d))

theorem verify_iff (s : Theory) (g : List QuotedTree) (w : QuotedTree) :
    verify s g w = true ↔ (loop s).Accepts (state (g.map Task.prove) w) := by
  induction w generalizing g with
  | leaf =>
    cases g with
    | nil => exact iff_of_true rfl (.stop rfl)
    | cons => exact iff_of_false (fun e => nomatch e) (reject rfl)
  | node u w _ ih =>
    cases g with
    | nil => exact iff_of_false (fun e => nomatch e) (reject rfl)
    | cons a g =>
      have z := prove_step s a u w (g.map Task.prove)
      rw [verify,List.map_cons]
      cases h : s[number (left u)]? with
      | none => rw [h] at z; exact iff_of_false (fun e => nomatch e) (reject z)
      | some c =>
        rw [h] at z
        simp only [Bool.and_eq_true,decide_eq_true_eq,ih,resume_iff z,expand,List.cons_append,compare_iff,
          List.map_append,List.map_map,requests,Function.comp_def]

theorem checked (s : Theory) (g w : QuotedTree) :
    verify s [g] w = true ↔ (checker s).Accepts (.node g w) :=
  verify_iff s [g] w

end Horn

end Hstar.KernelRun
