module

public import Hstar.Oracle.AppliedUniverse
import Hstar.Oracle.AppliedChain
public import Hstar.Oracle.CoverTest
import Hstar.Oracle.AppliedAcceleration

/-! # Interchangeable ground assertions with direct table application -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Work Work.Signed
open Indexed.Levels (request target request_iff)
variable {A : Type} {o : Ops A} {n m : Nat} {z : A} {b : Bool} {s : Bundle} {a : Claim}

namespace Applying
namespace Local

def premise (n : Nat) := (((conditions laws).meet (compile (request n))).meet Recursion.stages.ex).ex

theorem same (o : Ops A) (n : Nat) :
    (premise n).true o ↔ (Stronger.premise (target n)).true o := by
  rw [premise,Form.true,Form.holds_ex,Stronger.premise_iff]
  apply exists_congr
  intro z
  change (((conditions laws).holds o (Indexed.single z) ∧
    (compile (request n)).holds o (Indexed.single z)) ∧ _) ↔ _
  rw [conditions_iff,compile_closed,Form.holds_ex]
  refine and_congr ?_ (exists_congr fun _ => Recursion.stages_iff ..)
  exact ⟨fun ⟨h,j⟩ => ⟨h,(request_iff (Witness.selection h) n).mp j⟩,
    fun ⟨h,j⟩ => ⟨h,(request_iff h.selection n).mpr j⟩⟩

def theory (b : Bool) (n : Nat) := Presents.full b (premise n)

theorem interchangeable (b : Bool) (n : Nat) (s : Bundle) (a : Claim) :
    Proves (theory b n ++ s) a ↔ Proves (Stronger.theory b (target n) ++ s) a :=
  Presents.equivalent (fun o => same o n)

theorem conservative (b : Bool) (n : Nat) :
    Conservative (theory b n) (Detector.shortcuts ++ Support.signs) :=
  Presents.accelerates b (fun o k => Stronger.induction _ o ((same o n).mp k))

universe u

theorem sound (h : holds Hierarchy.relation.{u} (target n)) (b : Bool) :
    Certified (theory b n) := by
  apply Presents.full_ok
  apply (same ..).mpr
  have k : assume (Key.query (Stronger.premise (target n))) ∈ Stronger.theory b (target n) :=
    List.mem_append_right _ (.head _)
  exact (Key.valid _).mp ((Proves.fire k (fun _ => .k) (fun _ i => nomatch i)).sound
    (Stronger.sound h b))

theorem reads (i : m ≤ n) (o : Ops A) (h : (premise n).true o) :
    (Stronger.premise (tower m)).true o := by
  have j := (same o n).mp h
  match n with
  | 0 => exact Stronger.chain_reads i o j
  | 1 =>
    match m with
    | 0 =>
      obtain ⟨z,⟨g,_⟩,k⟩ := (Stronger.premise_iff o _).mp j
      exact (Stronger.premise_iff o _).mpr ⟨z,⟨g,fun _ => rfl⟩,k⟩
    | 1 => exact j
    | m + 2 => omega
  | n + 2 => exact Stronger.chain_reads i o j

theorem replay (i : m ≤ n) (d : Proves (Stronger.theory b (tower m) ++ s) a) :
    Proves (theory b n ++ s) a :=
  Stronger.replay (fun o => reads i o) d

theorem transfer {p : Sentence} (i : m ≤ n) (d : Derivation (tower m) p) (b : Bool) :
    Proves (theory b n) (Key.query (Stronger.conclusion (tower m) p)) := by
  simpa using replay (s := []) i (by simpa [Stronger.goal] using Stronger.translate b d :
    Proves (Stronger.theory b (tower m) ++ []) (Key.query (Stronger.conclusion (tower m) p)))

theorem eight (b : Bool) : Certified (theory b 8) := sound (n := 8) chain_eight b

end Local
end Applying
end Hstar.Observation.Completion.Reflection.FirstOrder
