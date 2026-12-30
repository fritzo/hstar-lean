module

public import Hstar.Oracle.WorkMenu
public import Hstar.Oracle.WorkCoverTransfer
public import Hstar.Oracle.WorkCancelTransfer
public import Hstar.Oracle.WorkRename
public import Hstar.Oracle.WorkComputation
import Hstar.Oracle.WorkDirectTransfer

/-! # Choose a foundation and any list of certified extensions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat

inductive Foundation where
  | cover (project flip : Bool)
  | reference (project : Bool)
  | direct (project : Bool) (plan : Direct.Plan)
  | internal (project : Bool) (plan : Direct.Plan)
  | named (project : Bool) (plan : Mixed.Rule → Alias.Policy)
  | cancellation (project : Bool)

def Foundation.block : Foundation → Block
  | .cover b f => ⟨Cover.theory b f,Cover.model b f⟩
  | .reference b => ⟨core b,core_certified b⟩
  | .direct b a => ⟨Direct.theory b a,Direct.model b a⟩
  | .internal b a => ⟨Direct.fragment b a,(Direct.model b a).sub (Direct.included b a)⟩
  | .named b a => ⟨Alias.theory a b,Alias.certified a b⟩
  | .cancellation b => ⟨Cancel.theory b,Cancel.model b⟩

def design (base : Foundation) (options : List Block) : Block :=
  base.block.combine (Block.assemble options)

theorem guarantee (base : Foundation) (options : List Block)
    {Γ : Power.Ctx} (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Proves (design base options).rules (target q)) ∧
    (Proves (design base options).rules (target q) → ∀ ρ : Power.Env Γ, q.trueAt ρ) := by
  have h : base.block.rules ⊆ (design base options).rules :=
    fun _ j => List.mem_append_left _ j
  have m := (design base options).sound
  cases base with
  | cover b f => exact Cover.arithmetic b f (Block.assemble options).sound q
  | reference b => exact arithmetic (b := b) h m _
  | direct b a => exact Direct.arithmetic (b := b) (a := a) h m _
  | internal b a =>
    exact ⟨Direct.positiveSource (b := b) (a := a) h,
      fun j => (Annihilator.Feedback.exactly q).mp (j.sound m)⟩
  | named b a => exact Alias.arithmetic (b := b) (a := a) h m _
  | cancellation b => exact Cancel.translate b h m q

end Hstar.Observation.Completion.Reflection.Work
