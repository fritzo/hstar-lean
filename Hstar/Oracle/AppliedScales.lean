module

public import Hstar.Oracle.AppliedUniverse
import Hstar.Oracle.AppliedChain
public import Hstar.Oracle.ScaleTest
import Hstar.Oracle.AppliedAcceleration

/-! # One family of levels sharing the ambient selections and mixtures -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Scales
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Work Work.Signed
open Indexed (Rule Models Named single pointRows norRows crossRows)
open Indexed.Graded (ask ask_iff)
variable {A : Type} {o : Ops A} {n m : Nat} {z : A} {b : Bool} {s : Bundle} {a : Claim}

def basic : List (Rule 0) :=
  [.ofFormula Classes.extensionality,pointRows,norRows,crossRows]

theorem base (k : accepts o z (head o z)) (d : Models (edge o z) (table o z) basic) :
    Basis (edge o z) (Named (table o z)) := by
  simp only [basic,Models,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,Rule.ofFormula_iff,pointRows,norRows,crossRows,Indexed.rowOf,
    Rule.true_ex,Rule.true_either,Rule.true_iff,Rule.trueAt] at d
  obtain ⟨g,j,u,v⟩ := d
  refine ⟨g,⟨⟨_,k⟩,rfl⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨y,i⟩ := j x
    exact ⟨y,Relations.same i⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    obtain ⟨w,i⟩ := u x y
    exact ⟨w,Relations.same i⟩
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  obtain ⟨w,i⟩ := v x y
  exact ⟨w,Relations.same i⟩

def acceptsAt (n : Nat) := (conditions basic).meet (compile (ask n))
def premise (n : Nat) := ((acceptsAt n).meet Recursion.stages.ex).ex

theorem accepts_iff (o : Ops A) (z : A) (n : Nat) :
    (acceptsAt n).holds o (single z) ↔ Witness o z ∧ holds (edge o z) (chain (n + 1)) := by
  rw [acceptsAt,Form.holds,conditions_iff,compile_closed]
  constructor
  · rintro ⟨⟨k,d⟩,p⟩
    obtain ⟨l,q⟩ := (ask_iff _ _ (base k d) n).mp p
    exact ⟨⟨k,fun r i => (Indexed.Selection.iff ..).mpr l r (subset i)⟩,q⟩
  rintro ⟨h,q⟩
  have j : basic ⊆ laws := by
    intro r
    simp only [basic,laws,List.mem_cons,List.not_mem_nil]
    tauto
  exact ⟨⟨h.1,fun r i => h.2 r (j i)⟩,(ask_iff _ _ h.universeOf.toBasis n).mpr ⟨h.selection,q⟩⟩

theorem same (o : Ops A) (n : Nat) :
    (premise n).true o ↔ (Stronger.premise (chain (n + 1))).true o := by
  rw [premise,Form.true,Form.holds_ex,Stronger.premise_iff]
  apply exists_congr
  intro z
  rw [Form.holds,Form.holds_ex]
  exact and_congr (accepts_iff o z n) (exists_congr fun _ => Recursion.stages_iff ..)

def theory (b : Bool) (n : Nat) := Presents.full b (premise n)

theorem interchangeable (b : Bool) (n : Nat) (s : Bundle) (a : Claim) :
    Proves (theory b n ++ s) a ↔ Proves (Stronger.theory b (chain (n + 1)) ++ s) a :=
  Presents.equivalent (fun o => same o n)

theorem conservative (b : Bool) (n : Nat) :
    Conservative (theory b n) (Detector.shortcuts ++ Support.signs) :=
  Presents.accelerates b (fun o k => Stronger.induction _ o ((same o n).mp k))

universe u

theorem sound (h : holds Hierarchy.relation.{u} (chain (n + 1))) (b : Bool) :
    Certified (theory b n) := by
  apply Presents.full_ok
  apply (same ..).mpr
  have k : assume (Key.query (Stronger.premise (chain (n + 1)))) ∈
      Stronger.theory b (chain (n + 1)) := List.mem_append_right _ (.head _)
  exact (Key.valid _).mp ((Proves.fire k (fun _ => .k) (fun _ i => nomatch i)).sound
    (Stronger.sound h b))

theorem transfer {p : Sentence} (i : m ≤ n + 1) (d : Derivation (tower m) p) (b : Bool) :
    Proves (theory b n) (Key.query (Stronger.conclusion (tower m) p)) := by
  simpa using (interchangeable b n [] _).mpr (by simpa using Stronger.chain_goal i d b :
    Proves (Stronger.theory b (chain (n + 1)) ++ []) (Key.query (Stronger.conclusion (tower m) p)))

theorem eight (b : Bool) : Certified (theory b 7) := sound chain_eight b

end Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Scales
