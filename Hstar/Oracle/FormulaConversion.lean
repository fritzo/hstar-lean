module

public import Hstar.Oracle.FormulaKeys
public import Hstar.Oracle.FirstOrderMeaning
public import Hstar.Oracle.WorkConservation

/-! # Replacing an assertion by its compressed spelling in arbitrary derivations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Work.Signed
variable {s t w : Bundle} {a : Claim}

theorem assume_iff : Handles (Proves s) [assume a] ↔ Proves s a := by
  constructor
  · exact fun h => h _ (.head _) (fun _ => .k) .forward (fun _ k => nomatch k)
  intro h c k σ l b d _
  obtain rfl := List.mem_singleton.mp k
  cases d with
  | forward => exact h
  | reverse _ _ i => cases i

theorem exchange {x y : Claim} (e : Proves (s ++ [assume y]) x) (p : Proves (s ++ [assume x]) a) :
    Proves (s ++ [assume y]) a :=
  replay ((native (fun _ k => List.mem_append_left _ k)).append (assume_iff.mpr e)) p

theorem replace {x y : Claim} (h : Conservative (s ++ [assume x]) w)
    (e : Proves (s ++ [assume y]) x) : Conservative (s ++ [assume y]) w := by
  apply iff_local.mpr
  intro c m σ l a d
  have p := iff_local.mp h c m σ d
  have r : s ++ [assume y] ⊆ s ++ [assume y] ++ l.map assume :=
    fun _ k => List.mem_append_left _ k
  have i : s ⊆ s ++ [assume y] := fun _ k => List.mem_append_left _ k
  exact replay (((native (List.Subset.trans i r)).append (assume_iff.mpr (lift r e))).append
    (native (fun _ k => List.mem_append_right _ k))) p

end Work.Signed

namespace FirstOrder.Key
open Work Work.Signed
open Delta (code red)
open Formal (push)
open Flat.Spell (top)
variable {s : Bundle} {b : Bool}

def term (p : Form 0) := pack Fin.elim0 p
def query (p : Form 0) := seq top (term p)
def compact (b : Bool) (p : Form 0) := core b ++ [assume (query p)]

theorem conversion (p : Form 0) : code (term p) = code p.term :=
  red.beta (correct (A := Audit.Open) _ _)

theorem derive_iff (h : core b ⊆ s) (p : Form 0) : Proves s (query p) ↔ Proves s (claim p) := by
  have a : Proves s (.eq (push top (term p)) (push top p.term)) :=
    .ap (.refl _) (equations h (conversion p))
  exact ⟨fun i => .yes i a,fun i => .yes i (.symm a)⟩

theorem valid (p : Form 0) : (query p).True ↔ p.true concrete := by
  rw [← claim_iff]
  change (seq top (term p)).True ↔ (seq top p.term).True
  have k : DataTerms.value (push top (term p)) = DataTerms.value (push top p.term) :=
    ((Proves.ap (.refl _) (equations (List.Subset.refl (core false)) (conversion p))) :
      Proves (core false) (.eq (push top (term p)) (push top p.term))).sound (core_certified false)
  simp only [seq,Claim.True,k]

theorem sound (b : Bool) (p : Form 0) : Certified (compact b p) ↔ p.true concrete :=
  ⟨fun h => (valid p).mp (h _ (List.mem_append_right _ (.head _)) (fun _ => .k) trivial),
    fun h => (core_certified b).append (certified_cons (fun _ _ => (valid p).mpr h) Work.nil)⟩

theorem interchangeable (h : core b ⊆ s) (p : Form 0) (a : Claim) :
    Proves (s ++ [assume (query p)]) a ↔ Proves (s ++ [fact p]) a := by
  have i (x : Claim) : core b ⊆ s ++ [assume x] := fun _ j => List.mem_append_left _ (h j)
  exact ⟨exchange ((derive_iff (i _) p).mpr (given s (l := [_]) (.head []))),
    exchange ((derive_iff (i _) p).mp (given s (l := [_]) (.head [])))⟩

end FirstOrder.Key
end Hstar.Observation.Completion.Reflection
