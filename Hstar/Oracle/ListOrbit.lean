module

public import Hstar.Oracle.OrbitObservers
public import Hstar.Oracle.VarianceRecursor
import Hstar.Oracle.CompletedOrder

/-! # Church lists over arbitrary completed elements are exactly one orbit -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest.Lists
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)
variable {d e f g x y z w a b r : Completion}

open DataTerms (value value_app value_comp)
open Reflection.Work

def add := B ○ S ○ (C •ₐ I)

theorem value_add : value Variance.prepend = add := by
  simp only [Variance.prepend,value_comp,value_app]
  rfl

theorem add_at (a t z h : Completion) :
    add •ₐ a •ₐ t •ₐ z •ₐ h = h •ₐ a •ₐ (t •ₐ z •ₐ h) := by
  rw [add,comp_apply,comp_apply,blue,subs_apply,tran_apply,identity_apply]

def encode : List Completion → Completion
  | [] => K
  | a :: l => add •ₐ a •ₐ encode l

theorem list_value {α : Type*} (p : α → Term) (l : List α) :
    value (Variance.list p l) = encode (l.map (value ∘ p)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Variance.list,List.map_cons,encode,value_app,ih,Variance.cons,Variance.post,
      value_app,value_app,value_app,value_app,add,comp_apply,comp_apply]
    rfl

theorem run_add (l r : List Completion) :
    run add (encode l) r = encode (r.reverse ++ l) := by
  induction r generalizing l with
  | nil => simp [run]
  | cons a r ih =>
    change run add (encode (a :: l)) r = _
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem run_empty (l : List Completion) : run add K l = encode l.reverse := by
  simpa only [List.append_nil,encode] using run_add [] l

def all := test add K
def allKey := key Variance.prepend .k

theorem all_value : value allKey = all := by
  rw [allKey,value_key,value_add]
  rfl

theorem orbit_eq : orbit add K = Set.range encode := by
  ext z
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨_,(run_empty l).symm⟩
  rintro ⟨l,rfl⟩
  exact ⟨l.reverse,by rw [run_empty,List.reverse_reverse]⟩

theorem all_le : all •ₐ f ≤ all •ₐ g ↔ ∀ l, f •ₐ encode l ≤ g •ₐ encode l := by
  have o := observes add K
  rw [orbit_eq] at o
  rw [all,o f g,Set.forall_mem_range]

theorem all_eq : all •ₐ f = all •ₐ g ↔ ∀ l, f •ₐ encode l = g •ₐ encode l := by
  simp only [le_antisymm_iff,all_le,forall_and]

def rebuild := C •ₐ I •ₐ add ○ C •ₐ I •ₐ K

theorem rebuild_at (x : Completion) : rebuild •ₐ x = x •ₐ K •ₐ add := by
  rw [rebuild,comp_apply,tran_apply,identity_apply,tran_apply,identity_apply]

theorem rebuild_correct : all •ₐ rebuild = all •ₐ I := by
  apply TraceTest.induction
  · intro a z
    rw [rebuild_at,add_at,rebuild_at]
  rw [rebuild_at,k_apply]

end Hstar.Observation.Completion.TraceTest.Lists
