module

public import Hstar.KernelRun.Check

/-! # Soundness on arbitrary certificate trees, including malformed steps -/

@[expose] public section
namespace Hstar.KernelRun

namespace Horn

variable {s : Theory}

def Good (s : Theory) (l : List Task) := ∀ a ∈ l, Task.Good s a

theorem good_nil : Good s [] := fun _ h => nomatch h

theorem good_cons {a : Task} {l : List Task} :
    Good s (a :: l) ↔ Task.Good s a ∧ Good s l := by
  simp [Good]

theorem good_expand {g x : QuotedTree} {c : Clause} {l : List Task}
    (i : c ∈ s) (h : Good s (expand c g x l)) : Good s (.prove g :: l) := by
  obtain ⟨e,j⟩ := good_cons.mp h
  change g = Reg.get x c.output at e
  subst g
  refine good_cons.mpr ⟨Derives.fire i x ?_,fun t ht => j t (List.mem_append_right _ ht)⟩
  intro r hr
  exact j _ (List.mem_append_left _ (List.mem_map_of_mem hr))

theorem equal_leaf (s : Theory) (l : List Task) (w : QuotedTree) :
    Block.step (state (.same .leaf .leaf :: l) w) (loop s) = .resume (state l w) := rfl

theorem equal_nodes (s : Theory) (l : List Task) (w a b c d : QuotedTree) :
    Block.step (state (.same (.node a b) (.node c d) :: l) w) (loop s) =
      .resume (state (.same a c :: .same b d :: l) w) := rfl

theorem end_step {l : List Task} {w : QuotedTree}
    (h : Block.step (state l w) (loop s) = .accept) : Good s l := by
  cases l with
  | nil => exact good_nil
  | cons a l =>
    cases a with
    | same u v => cases u <;> cases v <;> contradiction
    | prove g =>
      cases w with
      | leaf => contradiction
      | node u v =>
        rw [prove_step] at h
        split at h <;> contradiction

theorem back_step {l : List Task} {w y : QuotedTree}
    (h : Block.step (state l w) (loop s) = .resume y)
    (k : ∀ l w, state l w = y → Good s l) : Good s l := by
  cases l with
  | nil => cases w <;> contradiction
  | cons a l =>
    cases a with
    | same u v =>
      cases u <;> cases v
      · rw [equal_leaf] at h
        exact good_cons.mpr ⟨rfl,k _ _ (Signal.resume.inj h)⟩
      · contradiction
      · contradiction
      rw [equal_nodes] at h
      have a := k _ _ (Signal.resume.inj h)
      simp only [good_cons,Task.Good,QuotedTree.node.injEq] at a ⊢
      exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩
    | prove g =>
      cases w with
      | leaf => contradiction
      | node u v =>
        rw [prove_step] at h
        split at h
        · contradiction
        next c i => exact good_expand (List.mem_of_getElem? i) (k _ _ (Signal.resume.inj h))

theorem stack_sound {l : List Task} {w : QuotedTree}
    (h : (loop s).Accepts (state l w)) : Good s l := by
  generalize e : state l w = z at h
  induction h generalizing l w with
  | stop a => exact end_step (e.symm ▸ a)
  | more a _ ih => exact back_step (e.symm ▸ a) (fun _ _ i => ih i)

theorem sound {g w : QuotedTree} (h : (checker s).Accepts (.node g w)) : Derives s g :=
  (good_cons.mp (stack_sound (s := s) (l := [.prove g]) (w := w) h)).1

end Horn

end Hstar.KernelRun
