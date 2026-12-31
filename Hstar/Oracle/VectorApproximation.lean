module

public import Hstar.Oracle.VectorTable
public import Hstar.Oracle.ListCasesByLength
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.LeanVectorArrows

/-! # An increasing chain of explicit finite programs with exactly the specified completed table as supremum -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "C" => Term.c
local notation "BOT" => embed (⊥ : Behavior)

open StreamOrder (bit)

def entry (t : ℕ → Term) (i : ℕ) := C ▹ check i ▹ t i
def slice (t : ℕ → Term) : ℕ → Term
  | 0 => Term.bottom
  | n+1 => (slice t n).join (entry t n)

theorem join (a b : Term) : value (a.join b) = value a ⊔ value b := by
  rw [Term.join,value_app,value_app]
  exact j_apply ..

theorem growing (t : ℕ → Term) : Monotone fun n => value (slice t n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [slice,join]
  exact le_sup_left

theorem limit (t : ℕ → Term) : (⨆ n, value (slice t n)) = lookup (fun n => value (t n)) := by
  unfold lookup
  apply le_antisymm
  · apply iSup_le
    intro n
    induction n with
    | zero => rw [slice,DataTerms.value_bot]; exact embed_bot_le _
    | succ n ih =>
      rw [slice,join,entry,value_app,value_app]
      exact sup_le ih (le_iSup (fun i => value C •ₐ value (check i) •ₐ value (t i)) n)
  apply iSup_le
  intro n
  apply le_iSup_of_le (n+1)
  rw [slice,join,entry,value_app,value_app]
  exact le_sup_right

theorem entry_at (t : ℕ → Term) (n i : ℕ) :
    value (entry t n) •ₐ size i = if n = i then value (t n) else BOT := by
  rw [entry,value_app,value_app,vc,size,by_length,List.length_replicate]
  split
  · exact vi _
  exact bot_apply _

theorem slice_at (t : ℕ → Term) (n i : ℕ) :
    value (slice t n) •ₐ size i = if i < n then value (t i) else BOT := by
  induction n with
  | zero => rw [slice,DataTerms.value_bot,bot_apply,ite_eq_right (Nat.not_lt_zero _)]
  | succ n ih =>
    rw [slice,join,sup_app,ih,entry_at]
    by_cases e : n = i
    · subst n
      rw [ite_eq_left rfl,ite_eq_right (Nat.lt_irrefl _),ite_eq_left (Nat.lt_succ_self _),
        sup_eq_right.mpr (embed_bot_le _)]
    rw [ite_eq_right e,sup_eq_left.mpr (embed_bot_le _)]
    simp only [show i < n + 1 ↔ i < n by omega]

def rows (F : Arrow Bool Bool) (n : ℕ) := compile (F n)
def realize (F : Arrow Bool Bool) := lookup fun n => value (rows F n)

theorem realizes (F : Arrow Bool Bool) : Runs bit bit (realize F) F := by
  intro n x
  rw [realize,size,lookup_at,List.length_replicate]
  exact at_vector _ _

theorem partial_run (F : Arrow Bool Bool) {i n : ℕ} (h : i < n) (x : Vector Bool i) :
    value (slice (rows F) n) •ₐ size i •ₐ name bit x = name bit (F i x) := by
  rw [slice_at,ite_eq_left h]
  exact at_vector _ _

end Hstar.Observation.Completion.ScottData.LeanVec
