module

public import Hstar.Oracle.RegularAction
public import Hstar.Oracle.SpineOrder
import Hstar.Oracle.ReindexSeparation

/-! # Eliminating a finite multiplication table and its negative tests -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixr:60 " ◆ " => Term.comp
variable {m n l : ℕ} {s : Bundle}

variable {M : Type*} [Monoid M] (e : Fin n ≃ M)

def theory := Direct.equations ++ Spine.rules

theorem sound : Certified theory := by
  apply Certified.append _ Spine.certified
  have sub := Direct.included false (fun _ _ => none)
  exact (Direct.model _ _).sub fun _ h =>
    sub (List.mem_append_left _ (List.mem_append_left _ h))

theorem shift_injective : Function.Injective (shift e) := by
  intro a b h
  have p := congrFun h (e.symm 1)
  simpa only [shift,Equiv.apply_symm_apply,one_mul,Equiv.symm_apply_eq,Equiv.apply_symm_apply]
    using p

theorem apart {a b : M} (h : a ≠ b) :
    Proves theory (.nle (act e a) (act e b)) :=
  distinguish (fun _ i => List.mem_append_left _ i) (fun _ i => List.mem_append_right _ i)
    (fun p => h (shift_injective e p))

theorem exact_table (a b : M) :
    (Proves theory (.eq (act e a) (act e b)) ↔ a = b) ∧
    (Proves theory (.nle (act e a) (act e b)) ↔ a ≠ b) := by
  have k := classify (fun _ i => List.mem_append_left _ i) (fun _ i => List.mem_append_right _ i)
    sound (shift e a) (shift e b)
  exact ⟨k.1.trans (shift_injective e).eq_iff,k.2.trans (not_congr (shift_injective e).eq_iff)⟩

def law (p : M × M) := ground ⟨[],.eq (act e p.1 ◆ act e p.2) (act e (p.1 * p.2))⟩

theorem conservative (d : Direct.equations ⊆ s) (ps : List (M × M)) :
    Signed.Conservative s (ps.map (law e)) := by
  apply Signed.iff_local.mpr
  intro c i σ l a r
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp i
  cases r with
  | reverse _ _ j => cases j
  | forward =>
    simp only [Signed.Local,law,ground,List.map_nil,List.append_nil]
    exact multiply d e ..

theorem certified (ps : List (M × M)) : Certified (ps.map (law e)) :=
  (conservative e (s := theory) (fun _ i => List.mem_append_left _ i) ps).certified sound

end Hstar.Observation.Completion.Reflection.Work.Action
