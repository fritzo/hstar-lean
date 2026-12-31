module

public import Hstar.Oracle.FunctionTail
public import Hstar.Oracle.TraceComparison
import Hstar.Oracle.CompletedOrder

/-! # A domain of positions where relabeling and list constructors agree -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
open DataTerms (value value_app)

open TraceTest
namespace Tape
def position : ℕ → Completion
  | 0 => K
  | n + 1 => advance •ₐ position n

def entries := test (K •ₐ advance) K

theorem run_position (xs : List Completion) (n : ℕ) :
    run (K •ₐ advance) (position n) xs = position (n + xs.length) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    rw [run,k_apply,List.length_cons]
    apply (ih (n + 1)).trans
    congr 1
    omega

theorem on_entries (f g : Completion) :
    entries •ₐ f = entries •ₐ g ↔ ∀ n, f •ₐ position n = g •ₐ position n := by
  rw [entries,test_eq]
  change (∀ l, f •ₐ run _ (position 0) l = g •ₐ run _ (position 0) l) ↔ _
  simp only [run_position,zero_add]
  exact ⟨fun h n => by simpa only [List.length_replicate] using h (List.replicate n I),
    fun h l => h l.length⟩

theorem get (z : Completion) (xs : List Completion) (n : ℕ) :
    encode z xs •ₐ position n = xs[n]?.getD z := by
  induction xs generalizing n with
  | nil => rw [encode,k_apply]; simp
  | cons a xs ih =>
    cases n with
    | zero => rw [encode,position,Horn.pair_at,k_apply]; simp
    | succ n => rw [encode,position,Horn.pair_at,advance_at,ih]; simp

theorem map (f z : Completion) (xs : List Completion) :
    entries •ₐ (f ○ encode z xs) =
      entries •ₐ encode (f •ₐ z) (xs.map (app f)) := by
  apply (on_entries ..).mpr
  intro n
  rw [comp_apply,get,get,List.getElem?_map]
  cases xs[n]? <;> rfl

end Tape

end Hstar.Observation.Completion.Relabel
