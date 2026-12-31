module

public import Hstar.Oracle.UniverseChain
import Hstar.Oracle.UniverseRestriction
public import Hstar.Oracle.AppliedUniverse

/-! # Share the universe test across arbitrary finite depths

A single proof can use any finite selection of the earlier requests.
Even unrelated deductions and future rules survive replacing the nested
assertion by the shared test.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
universe u
variable {m n : Nat} {α : Type u} {e : α → α → Prop} {P : α → Prop} {x : α}

theorem Trail.shorten (h : Trail e P n x) (i : m ≤ n) : Trail e P m x := by
  induction n generalizing x m with
  | zero => have := Nat.eq_zero_of_le_zero i; subst m; exact h
  | succ n ih =>
    obtain ⟨g,y,j,k⟩ := h
    cases m with
    | zero => exact g
    | succ m => exact ⟨g,y,j,ih k (Nat.le_of_succ_le_succ i)⟩

theorem smaller (i : m ≤ n) (h : holds e (chain n)) : holds e (tower m) := by
  cases m with
  | zero => exact fun _ => rfl
  | succ m =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ i)
    | succ n =>
      obtain ⟨x,k⟩ := extract h
      exact (k.shorten (Nat.le_of_succ_le_succ i)).towerOf

theorem chain_eight : holds relation.{8} (chain 8) :=
  first.{0}.more.more.more.more.more.more.more.valid

end Hstar.Membership.Hierarchy

namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work Work.Signed
variable {b : Bool} {s : Bundle} {a : Claim}

namespace Presents

theorem changePremise {p q : Form 0}
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o → q.true o)
    (u : Proves (full b q ++ s) a) : Proves (full b p ++ s) a := by
  have i : core b ⊆ full b p := List.Subset.trans
    (fun _ j => List.mem_append_left _ j) (subset b)
  have e : assume (Key.query p) ∈ full b p := List.mem_append_right _ (.head _)
  have w := (Key.derive_iff i _).mp (.fire e (fun _ => .k) (fun _ j => nomatch j))
  have v := (Key.derive_iff i _).mpr (derive i w h)
  have k : full b p ⊆ full b p ++ s := fun _ j => List.mem_append_left _ j
  exact Signed.replay (((native (List.Subset.trans
    (show background b ⊆ full b p from fun _ j => List.mem_append_left _ j)
    k)).append (assume_iff.mpr (lift k v))).append (native (fun _ j =>
      List.mem_append_right _ j))) u

theorem equivalent {p q : Form 0}
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o ↔ q.true o) :
    Proves (full b p ++ s) a ↔ Proves (full b q ++ s) a :=
  ⟨changePremise (fun o => (h o).mpr),changePremise (fun o => (h o).mp)⟩

end Presents

namespace Applying.Stronger
open Hstar.Membership Hstar.Membership.Hierarchy
variable {m n : Nat} {p q : Sentence}

/-- Derivations are preserved when replacing the existence premise by
any premise implying it over abstract program algebras. -/
theorem replay {p' : Form 0} (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p'.true o → (premise q).true o)
    (u : Proves (theory b q ++ s) a) : Proves (Presents.full b p' ++ s) a :=
  Presents.changePremise h u

theorem chain_reads (i : m ≤ n) {A : Type} (o : Ops A) (h : (premise (chain n)).true o) :
    (premise (tower m)).true o := by
  obtain ⟨z,⟨g,j⟩,k⟩ := (premise_iff o _).mp h
  exact (premise_iff o _).mpr ⟨z,⟨g,smaller i j⟩,k⟩

theorem chain_replay (i : m ≤ n) (u : Proves (theory b (tower m) ++ s) a) :
    Proves (theory b (chain n) ++ s) a :=
  replay (fun o => chain_reads i o) u

theorem chain_goal (i : m ≤ n) (d : Derivation (tower m) p) (b : Bool) :
    Proves (theory b (chain n)) (Key.query (conclusion (tower m) p)) := by
  simpa using chain_replay (s := []) i (by simpa [goal] using translate b d :
    Proves (theory b (tower m) ++ []) (Key.query (conclusion (tower m) p)))

theorem eight (b : Bool) : Certified (theory b (chain 8)) := sound chain_eight b

end Applying.Stronger
end Hstar.Observation.Completion.Reflection.FirstOrder
