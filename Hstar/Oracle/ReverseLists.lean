module

public import Hstar.Oracle.ListOrbit
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A short reversal program with a genuinely restricted involution law -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest.Lists
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
variable {d e f g x y z w a b r : Completion}

open DataTerms (value value_app value_comp)

local notation "L" => C •ₐ B

def rev := C ○ (L •ₐ (B •ₐ L)) ○ (C •ₐ I •ₐ I)

def revKey : Term :=
  let p := Term.c ▹ Term.b
  Term.c ◆ (p ▹ (Term.b ▹ p)) ◆ (Term.c ▹ Term.identity ▹ Term.identity)

theorem rev_value : value revKey = rev := by
  simp only [revKey,value_app,value_comp]
  rfl

theorem rev_at (t z h : Completion) :
    rev •ₐ t •ₐ z •ₐ h = t •ₐ I •ₐ (L ○ h) •ₐ z := by
  rw [rev,comp_apply,comp_apply,tran_apply I I t,identity_apply,tran_apply,pre,comp_apply]
  rfl

theorem append (l m : List Completion) (z h : Completion) :
    encode (l ++ m) •ₐ z •ₐ h = encode l •ₐ (encode m •ₐ z •ₐ h) •ₐ h := by
  induction l with
  | nil => rw [List.nil_append,encode,k_apply]
  | cons a l ih => rw [List.cons_append,encode,add_at,ih,encode,add_at]

theorem reverse (l : List Completion) : rev •ₐ encode l = encode l.reverse := by
  apply ext_app
  intro z
  apply ext_app
  intro h
  rw [rev_at]
  induction l generalizing z with
  | nil => rw [List.reverse_nil,encode,k_apply,k_apply,identity_apply]
  | cons a l ih =>
    rw [List.reverse_cons,append,encode,add_at,comp_apply,pre,comp_apply,ih,encode,
      add_at,encode,k_apply]

theorem reverse_reverse : all •ₐ (rev ○ rev) = all •ₐ I := by
  apply all_eq.mpr
  intro l
  rw [comp_apply,reverse,reverse,List.reverse_reverse,identity_apply]

theorem rev_twice (t z h : Completion) :
    rev •ₐ (rev •ₐ t) •ₐ z •ₐ h = t •ₐ I •ₐ (L ○ L ○ h) •ₐ I •ₐ z := by
  rw [rev_at,rev_at]

/-- A finite off-domain input separates both directions of comparison. -/
theorem fails :
    ¬ rev ○ rev ≤ I ∧ ¬ I ≤ rev ○ rev := by
  let u := K •ₐ (K •ₐ K)
  have left : (rev ○ rev) •ₐ u •ₐ I •ₐ I = I := by
    rw [comp_apply,rev_twice]
    unfold u
    rw [k_apply,k_apply,k_apply]
  have right : I •ₐ u •ₐ I •ₐ I = K := by
    unfold u
    rw [identity_apply,k_apply,k_apply]
  have bad : ¬ TOP ≤ BOT := fun i =>
    Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) i))
  constructor
  · intro i
    have j := app_mono (app_mono (app_mono i (le_refl u)) (le_refl I)) (le_refl I)
    rw [left,right] at j
    have k := app_mono (app_mono j (le_refl I)) (le_refl TOP)
    rw [identity_apply,identity_apply,k_apply] at k
    have v := app_mono k (le_refl BOT)
    rw [top_apply,identity_apply] at v
    exact bad v
  intro i
  have j := app_mono (app_mono (app_mono i (le_refl u)) (le_refl I)) (le_refl I)
  rw [left,right] at j
  have k := app_mono (app_mono j (le_refl I)) (le_refl BOT)
  rw [identity_apply,identity_apply,k_apply] at k
  have v := app_mono k (le_refl TOP)
  rw [bot_apply,identity_apply] at v
  exact bad v

end Hstar.Observation.Completion.TraceTest.Lists
