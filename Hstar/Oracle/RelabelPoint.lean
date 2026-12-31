module

public import Hstar.Oracle.RelabelCode
import Hstar.Oracle.RelabelDiagonal
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.TraceTest
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # A consumer of predicates is evaluation at one point -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)
local notation "P" => embed (Algebra.denote Term.pair)
open DataTerms (value value_app)

open Reflection
open Formal (first second pointwise)
open Shallow.Basis (hd_pair tl_pair)
open Merge (value_first value_second point_at)
open TraceTest (blue)

def Respects (q p : Completion) := ∀ f, q •ₐ (p ○ f) = p •ₐ (q •ₐ f)

theorem respects_comp {q p r : Completion}
    (a : Respects q p) (b : Respects q r) : Respects q (p ○ r) := by
  intro f
  rw [show (p ○ r) ○ f = p ○ r ○ f from ext_app fun z => by simp only [comp_apply],
    a,b,comp_apply]

theorem respects_const {q : Completion} {p : Term} (a : Respects q (value p)) :
    Commutes (fun x : Unit → Completion => q •ₐ (K •ₐ x ())) p := by
  intro x
  have w : K •ₐ (value p •ₐ x ()) = value p ○ (K •ₐ x ()) :=
    ext_app fun v => by rw [k_apply,comp_apply,k_apply]
  dsimp only
  rw [w,a]

theorem consumer {q : Completion} :
    Respects q (value push) ∧ Respects q (value dispatch) ↔
      ∀ f, q •ₐ f = f •ₐ (q •ₐ I) := by
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨l,r,c,d⟩ := generate (a := first) (b := second) (c := pointwise first second)
      (d := seed) (Respects q) (fun _ _ => respects_comp) s t
    have k : Natural (fun x : Unit → Completion => q •ₐ (K •ₐ x ())) :=
      ⟨respects_const l,respects_const r,respects_const c,respects_const d⟩
    intro f
    let z := S •ₐ (B •ₐ P •ₐ (K •ₐ f)) •ₐ I
    have at_z (x : Completion) : z •ₐ x = pair f x := by
      unfold z
      rw [subs_apply,blue,k_apply,identity_apply]
      rfl
    have a : value first ○ z = K •ₐ f := ext_app fun x => by
      rw [comp_apply,at_z,value_first,hd_pair,k_apply]
    have b : value second ○ z = I := ext_app fun x => by
      rw [comp_apply,at_z,value_second,tl_pair,identity_apply]
    have e : value (pointwise first second) ○ z = f := ext_app fun x => by
      rw [comp_apply,at_z,point_at,value_first,value_second,hd_pair,tl_pair]
    have j := c z
    rw [e,point_at,← l,← r,a,b] at j
    rw [j,show q •ₐ (K •ₐ f) = f from k.fixes f]
  intro k
  constructor <;> intro f <;> rw [k (_ ○ f),k f,comp_apply]

end Hstar.Observation.Completion.Relabel
