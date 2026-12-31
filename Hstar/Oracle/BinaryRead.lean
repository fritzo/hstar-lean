module

public import Hstar.Oracle.BinaryLanguage
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Reading a word in front of an arbitrary program -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
open scoped Algebra
open Work
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "P" => Term.pair
local notation "Z" => Term.bottom
local notation "T" => Term.top
variable {A : Type} [CombinatoryAlgebra A] {u v : List Bool}
local notation "V(" t ")" => (Algebra.denote t : A)
open DataTerms (value value_app value_comp)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
variable {L M : Set (List Bool)}
local infixl:75 " ⋅ " => app
local notation "kc" => embed (Algebra.denote Term.k)
local notation "ic" => embed (Algebra.denote Term.identity)
local notation "sc" => embed (Algebra.denote Term.s)
local notation "rc" => (kc ⋅ ic)

def Accept (x : Completion) (v : List Bool) := value (query v) ⋅ x ≠ BOT

def view (x : Completion) := x ⋅ value seed ⋅ value zero ⋅ value one

theorem apply_arg (x : Completion) (t : Term) (l : List Term) :
    value (reader (t :: l)) ⋅ x = value (reader l) ⋅ (x ⋅ value t) := by
  rw [reader,value_comp,comp_apply,value_app,value_app]
  change _ ⋅ (embed (Algebra.denote Term.c) ⋅ ic ⋅ _ ⋅ _) = _
  rw [tran_apply,identity_apply]

theorem bottom (l : List Term) : value (reader l) ⋅ BOT = BOT := by
  induction l with
  | nil => exact identity_apply _
  | cons _ _ ih => rw [apply_arg,bot_apply,ih]

theorem start (v : List Bool) (x : Completion) :
    value (query v) ⋅ x = value (reader (test v)) ⋅ view x := by
  rw [query,args,apply_arg,apply_arg,apply_arg]; rfl

theorem a_zero (x : Completion) :
    view (comp (value (bit false)) x) = kc ⋅ pair (view x) BOT := by
  rw [view,comp_apply,bit,value_app]
  change sc ⋅ embed (Algebra.denote Term.b) ⋅ _ ⋅ _ ⋅ _ = _
  rw [subs_apply]
  change comp (value zero) _ ⋅ _ = _
  rw [comp_apply]
  change value zero ⋅ view x = _
  rw [zero,value_comp,comp_apply,value_app,value_app,DataTerms.value_bot]
  change kc ⋅ (embed (Algebra.denote Term.c) ⋅ _ ⋅ _ ⋅ _) = _
  rw [tran_apply]
  rfl

theorem a_one (x : Completion) :
    view (comp (value (bit true)) x) = kc ⋅ pair BOT (view x) := by
  rw [view,comp_apply,bit,value_app]
  change comp (value (Term.s ▹ I)) _ ⋅ _ ⋅ _ = _
  rw [comp_apply,value_app]
  change sc ⋅ ic ⋅ _ ⋅ _ = _
  rw [subs_apply,identity_apply]
  change value one ⋅ view x = _
  rw [one,value_comp,comp_apply,value_app,DataTerms.value_bot]
  rfl

theorem advance (c : Bool) (x : Completion) (v : List Bool) :
    Accept (comp (value (bit c)) x) v ↔ ∃ w, v = c :: w ∧ Accept x w := by
  unfold Accept
  cases v with
  | nil =>
    cases c <;> simp [start,test,apply_arg,a_zero,a_one,DataTerms.value_bot,k_apply,
      Horn.pair_at,bot_apply,bottom]
  | cons b v =>
    have i : value K = kc := rfl
    have j : value (K ▹ I) = rc := by rw [value_app]; rfl
    cases b <;> cases c <;>
      simp [start,test,apply_arg,a_zero,a_one,i,j,k_apply,Horn.pair_at,identity_apply,bottom]

theorem word_before (u : List Bool) (x : Completion) (v : List Bool) :
    Accept (comp (value (code u)) x) v ↔ ∃ w, v = u ++ w ∧ Accept x w := by
  induction u generalizing v with
  | nil =>
    have e : comp (value (code [])) x = x := by
      apply ext_app
      intro a
      rw [comp_apply]
      exact identity_apply _
    simp [e]
  | cons c u ih =>
    have e : comp (value (code (c :: u))) x =
        comp (value (bit c)) (comp (value (code u)) x) := by
      apply ext_app
      intro a
      simp only [code,value_comp,comp_apply]
    rw [e,advance]
    simp only [ih,List.cons_append]
    constructor
    · rintro ⟨_,rfl,w,rfl,k⟩
      exact ⟨w,rfl,k⟩
    rintro ⟨w,rfl,k⟩
    exact ⟨_,rfl,w,rfl,k⟩

end Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
