module

public import Hstar.Oracle.CantorStep
public import Hstar.Oracle.PresentedBits
public import Hstar.Oracle.UniformPower
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.MergeSwitch

/-! # A fixed observer program for all binary prefix depths -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery.Cantor
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "P" => Term.pair

open ScottData (bits vi vk after branches power uniform branches_at size)
open StreamOrder (bit)

theorem more (s : ℕ → Bool) (n : ℕ) :
    approx s (n+1) = value P •ₐ bit (s 0) •ₐ approx (s ∘ Nat.succ) n := by
  have h := at_step (value I) s n
  rw [vi,rest,comp_apply,vi,advance,value_app,show value (letter (s 0)) = bit (s 0)
    from congrArg embed (letter_at (s 0))] at h
  exact h

theorem prefixes (n : ℕ) : after bits (value P) (value Term.bottom) n =
    Set.range (fun s => approx s n) := by
  induction n with
  | zero =>
    rw [after,DataTerms.value_bot]
    ext t
    exact ⟨fun h => ⟨fun _ => false,(Set.mem_singleton_iff.mp h).symm⟩,
      by rintro ⟨s,rfl⟩; exact Set.mem_singleton _⟩
  | succ n ih =>
    rw [after,ih]
    ext t
    constructor
    · rintro ⟨_,⟨b,rfl⟩,_,⟨s,rfl⟩,rfl⟩
      let u : ℕ → Bool := fun i => Nat.casesOn i b s
      exact ⟨u,more u n⟩
    rintro ⟨s,rfl⟩
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,more s n⟩

def tower := power branches P Term.bottom
def goal := K ▹ Term.top

theorem compare (f : Completion) (n : ℕ) :
    value tower •ₐ size n •ₐ (value Term.div ○ f) =
    value tower •ₐ size n •ₐ value goal ↔ enough f n := by
  have h := uniform branches_at P Term.bottom n
  rw [prefixes] at h
  rw [tower,h.eq,Set.forall_mem_range]
  simp only [goal,comp_apply,value_app,vk,Reflection.Merge.value_div,Reflection.Merge.value_top,
    Reflection.Complement.div_top,enough]

end Hstar.Observation.Completion.Discovery.Cantor
