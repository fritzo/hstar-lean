module

public import Hstar.Oracle.MaskBoolean
import Hstar.Oracle.MaskMeet
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder

/-! # A finite retraction reading every visible coordinate of a deflation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Center
open DataTerms (value value_app value_comp)
open MaskStream Samples.Deflation
local notation "v(" x ")" => value x
local notation "V" => Completion.embed (Algebra.denote Term.closure)
local notation "I" => Completion.embed (Algebra.denote Term.identity)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "U" => name Set.univ
local infixr:60 " ◆ " => Term.comp
local infixl:70 " ▹ " => Term.app
variable {p q : Completion}

def bit : Term := check ◆ (.box ▹ .identity)
def decode : Term := .closure ▹ advance ▹ (putL ◆ bit)
def canonicalize : Term := (Term.k ▹ floorTerm).join decode

theorem bit_at (d : p ≤ I) : app v(bit) p = flag (0 ∈ seen p) := by
  have e : 0 ∈ seen p ↔ app p I ≠ bot := by
    change ¬ p ≤ gap 0 ↔ _
    rw [gap,miss_iff prime_bot d]
    exact not_congr ⟨fun h => le_antisymm h (embed_bot_le _),Eq.le⟩
  rw [bit,value_comp,comp_apply,value_app,Term.box,value_app]
  change app v(check) (app (app (app (Completion.embed (Algebra.denote Term.c)) I) I) p) = _
  rw [tran_apply,identity_apply]
  by_cases h : app p I = bot
  · rw [flag_no (mt e.mp (not_not.mpr h)),h,check_neg]
  rw [flag_yes (e.mpr h),check_pos (app_le d le_rfl) h]

theorem next_le (d : p ≤ I) : app v(readR) p ≤ I := by
  rw [tail_eq d]
  exact app_le (out_le d) le_rfl

theorem stage_at (d : p ≤ I) (n : ℕ) :
    app ((app v(advance))^[n] v(putL ◆ bit)) p = place n (flag (n ∈ seen p)) := by
  induction n generalizing p with
  | zero =>
    rw [Function.iterate_zero_apply,value_comp,comp_apply,bit_at d]
    rfl
  | succ n ih =>
    have h : (n+1 ∈ seen p) = (n ∈ seen (app v(readR) p)) :=
      propext (not_congr (gap_succ d n))
    rw [Function.iterate_succ_apply',advance_at,ih (next_le d),place_succ,h]

theorem decode_at (d : p ≤ I) : app v(decode) p = name (seen p) := by
  rw [decode,value_app,value_app,show v(Term.closure) = V from rfl,
    closure_sup _ _ advance_sup,iSup_app_left,name,pack]
  exact iSup_congr fun n => stage_at d n

theorem exact (d : p ≤ I) : app v(canonicalize) p = region (seen p) := by
  have j : v(canonicalize) = app (Completion.embed (Algebra.denote Term.k)) floor ⊔ v(decode) := by
    rw [canonicalize,Term.join,value_app,value_app,value_app,floor_exact]
    exact j_apply _ _
  rw [j,sup_app,k_apply,decode_at d]
  rfl

end Center

end Hstar.Observation.Completion.Reflection.Work
