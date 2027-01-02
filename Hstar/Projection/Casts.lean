module

public import Hstar.Projection.Translation
import Hstar.Pomagma.CompletedTypes
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure

/-! # Comparing casts at operations with casts at equality

The same generated domains observe both versions. The added Scott closures
fix the intended data. They can have other fixed points as well.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection Work
open DataTerms (value value_app value_comp)
open ScottData (encode vk vi vb vc vs)
open Cut (numeral)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "R" => Term.inr
local notation "F" => (K ▹ I)
local notation "V" => Term.closure

namespace Cast

def list := V ▹ mapList I
def nat := V ▹ fold K (post R)
def bool := V ▹ DataTerms.cases K F
def arrow (a b : Term) := Term.typeArrow ▹ a ▹ b
def binary (a b c : Term) := arrow a (arrow b c)

theorem apply_cast (a b f : Term) (x : Completion) :
    value (arrow a b ▹ f) •ₐ x = value b •ₐ (value f •ₐ (value a •ₐ x)) := by
  rw [arrow,value_app,value_app,value_app]
  exact Pomagma.Completed.arrow_apply ..

theorem apply_binary (a b c f : Term) (x y : Completion) :
    value (binary a b c ▹ f) •ₐ x •ₐ y =
      value c •ₐ (value f •ₐ (value a •ₐ x) •ₐ (value b •ₐ y)) := by
  rw [binary,apply_cast,arrow,value_app,value_app]
  exact Pomagma.Completed.arrow_apply ..

theorem list_fixed (xs : List Completion) : value list •ₐ encode xs = encode xs := by
  rw [list,value_app]
  apply closure_fixed
  rw [read_map,show app (value I) = id from funext vi,List.map_id]

theorem nat_fixed (n : ℕ) : value nat •ₐ numeral n = numeral n := by
  rw [nat,value_app]
  apply closure_fixed
  apply Eq.le
  induction n with
  | zero => rw [read_fold,show numeral 0 = value K from rfl,vk]
  | succ n ih =>
    unfold post at ih
    rw [read_fold,select_succ,post,value_app,vb,ih,succ_at]

theorem bool_fixed (x : Completion) (h : x = value K ∨ x = value F) : value bool •ₐ x = x := by
  rw [bool,value_app]
  apply closure_fixed
  apply Eq.le
  have e : value (DataTerms.cases K F) •ₐ x = x •ₐ value K •ₐ value F := by
    simp only [DataTerms.cases,value_comp,value_app,comp_apply,vc,vi]
  rw [e]
  rcases h with rfl | rfl
  · exact vk _ _
  rw [value_app,vk,vi]

def mapOp (f : Term) := arrow list list ▹ mapList f
def getOp (f : Term) := binary list nat I ▹ lookup f
def add := binary nat nat nat ▹ addition
def mul := binary nat nat nat ▹ multiply
def sq := Term.s ▹ mul ▹ I
def twice := (mul ▹ two) ◆ sq ◆ (arrow nat nat ▹ R)
def test := binary nat nat bool ▹ sameNat

def maps (f g : Term) : Query := ⟨overLists,mapOp g ◆ mapOp f,mapOp (g ◆ f)⟩
def vectors (f : Term) : Query := ⟨overLists,getOp I ◆ mapOp f,getOp f⟩
def sums : Query := ⟨overNumbers,add,C ▹ add⟩
def irrational : Query := ⟨overNumbers,pre twice ◆ test ◆ sq,K ▹ (K ▹ F)⟩

theorem map_at (f : Term) (xs : List Completion) :
    value (mapOp f) •ₐ encode xs = value (mapList f) •ₐ encode xs := by
  rw [mapOp,apply_cast,list_fixed,read_map,list_fixed]

theorem get_at (f : Term) (xs : List Completion) (i : Completion) :
    value (getOp f) •ₐ encode xs •ₐ i = value (lookup f) •ₐ encode xs •ₐ (value nat •ₐ i) := by
  rw [getOp,apply_binary,list_fixed,vi]

theorem maps_iff (f g : Term) :
    Valid (value (maps f g).project) ↔ Valid (value (Projection.maps f g).project) := by
  rw [maps,Projection.maps,on_lists,on_lists]
  simp only [value_comp,comp_apply,map_at,read_map]

/-- The cast table follows from the raw table, with exact agreement at each numeral. -/
theorem vectors_of (f : Term) (h : Valid (value (Projection.vectors f).project)) :
    Valid (value (vectors f).project) := by
  rw [Projection.vectors,on_lists] at h
  rw [vectors,on_lists]
  intro xs
  have k := h xs
  rw [value_comp,comp_apply,read_map] at k
  apply ext_app
  intro i
  rw [value_comp,comp_apply,map_at,read_map,get_at,get_at,k]

theorem sums_iff : Valid (value sums.project) ↔ Valid (value Projection.sums.project) := by
  rw [sums,Projection.sums,on_numbers,on_numbers]
  have k (m n : ℕ) : value add •ₐ numeral m •ₐ numeral n = numeral (m+n) := by
    rw [add,apply_binary,nat_fixed,nat_fixed,read_add,nat_fixed]
  simp only [value_app,vc,k,read_add]

theorem mul_at (m n : ℕ) : value mul •ₐ numeral m •ₐ numeral n = numeral (m*n) := by
  rw [mul,apply_binary,nat_fixed,nat_fixed,read_mul,nat_fixed]

theorem sq_at (n : ℕ) : value sq •ₐ numeral n = numeral (n*n) := by
  rw [sq,value_app,value_app,vs,vi,mul_at]

theorem twice_at (n : ℕ) :
    value twice •ₐ numeral n = numeral (2*((n+1)*(n+1))) := by
  rw [twice,value_comp,value_comp,comp_apply,comp_apply,apply_cast,nat_fixed,succ_at,
    nat_fixed,sq_at,value_app,read_two,mul_at]

theorem irrational_iff :
    Valid (value irrational.project) ↔ Valid (value Projection.irrational.project) := by
  have k (m n : ℕ) : value test •ₐ numeral m •ₐ numeral n =
      value sameNat •ₐ numeral m •ₐ numeral n := by
    rw [test,apply_binary,nat_fixed,nat_fixed]
    apply bool_fixed
    rw [read_same]
    split <;> simp
  rw [irrational,Projection.irrational,Compact.agrees,originalIrrational,on_numbers,on_numbers]
  simp only [pre,value_comp,value_app,comp_apply,vc,vb,sq_at,read_square,
    twice_at,read_double,k]

end Cast
end Hstar.Observation.Completion.Projection
