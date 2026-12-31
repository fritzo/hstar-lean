module

public import Hstar.Oracle.StreamNames
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback

/-! # Rebuilding the canonical stream from an arbitrary name -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "BOT" => embed (⊥ : Behavior)
variable {x : Completion}

open PartrecCompiler (num)
open StreamOrder

def canonical := ⨆ n : Nat,
  Kernel.pack (fun i => if i < n then C •ₐ I •ₐ embed (num i) else BOT)

theorem canonical_at {α : Type} {u : α → Completion} {s : ℕ → α}
    (h : Names u s x) : canonical •ₐ x = table u s := by
  rw [canonical,iSup_app_left,table]
  apply iSup_congr
  intro n
  simp only [partialTable,Kernel.pack,iSup_app_left,comp_apply,k_apply]
  apply iSup_congr
  intro i
  split
  · rw [tran_apply,identity_apply,h i]
  rw [bot_apply]

end Hstar.Observation.Completion.Discovery
