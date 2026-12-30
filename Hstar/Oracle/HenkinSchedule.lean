module

import Hstar.Oracle.MembershipHull
public import Hstar.Oracle.MembershipSyntax
public import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Enumerate each finite request arbitrarily late
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Henkin

abbrev Request := Σ n, Formula n × (Fin n → Nat)

theorem enumeration : ∃ f : Nat → Request, Function.Surjective f := by
  let _ : Nonempty Request := ⟨⟨1,.eq 0 0,fun _ => 0⟩⟩
  exact exists_surjective_nat Request

def task (t : Nat) := enumeration.choose t.unpair.1

theorem scheduled (r : Request) (k : Nat) : ∃ t ≥ k, task t = r := by
  obtain ⟨i,h⟩ := enumeration.choose_spec r
  exact ⟨Nat.pair i k,Nat.right_le_pair _ _,by simpa only [task,Nat.unpair_pair] using h⟩

end Hstar.Membership.Henkin
