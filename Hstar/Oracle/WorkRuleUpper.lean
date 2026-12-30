module

public import Hstar.Oracle.WorkRuleTruth
public import Hstar.Oracle.Profile

/-! # A coanalytic upper bound for native Horn validity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Hstar.QLess Hstar.PartrecCompiler Hstar.EffectiveHierarchy
open Profile (realize stack)
open Arithmetical (asSet)
open DataTerms (value)

private theorem compare_stacks {x y : Completion}
    (h : ∀ a, stack a ∈ x.carrier → stack a ∈ y.carrier) : x ≤ y :=
  (iSup_embed_below x).ge.trans (iSup_le fun b =>
    (Profile.below_iff _ _).mpr fun a k => h a (b.property k))

private theorem equal_stacks (x y : Completion) :
    (∀ a, stack a ∈ x.carrier ↔ stack a ∈ y.carrier) ↔ x = y :=
  ⟨fun h => le_antisymm (compare_stacks fun a => (h a).mp)
    (compare_stacks fun a => (h a).mpr),by rintro rfl a; rfl⟩

variable {α : Type} [Primcodable α]
def Effective (a : α → Atom) :=
  Primrec (fun i => (a i).parts.1) ∧
  Primrec (fun i => encodeTerm (point (a i).parts.2.1)) ∧
  Primrec (fun i => encodeTerm (point (a i).parts.2.2))

theorem fixed (a : Atom) : Effective (fun _ : α => a) :=
  ⟨Primrec.const _,Primrec.const _,Primrec.const _⟩

def assign (r : ℕ → ℕ) := valuation (realize (asSet r))

theorem arithmetic {a : α → Atom} (h : Effective a) :
    Arithmetical fun r x => (a x).meaning (assign r) := by
  have e := ((Profile.sees_arith (h.2.1.comp Primrec.fst) Primrec.snd).iff
    (Profile.sees_arith (h.2.2.comp Primrec.fst) Primrec.snd)).all
  apply (e.iff (Arithmetical.ofPrimrecPred (Primrec.eq.comp h.1 (Primrec.const false)))).congr
  intro r x
  simp only [Profile.sees_iff,Profile.val_encode,equal_stacks]
  unfold Atom.meaning Atom.signed assign
  rw [← evaluated,← evaluated]
  unfold value
  cases (a x).parts.1 <;> simp

/-- Give effective listings of both sides of every comparison. The set of
active premise indices can vary with the input, without a fixed arity bound. -/
structure Presentation (c : ℕ → Law) where
  input : ℕ × ℕ → Atom
  active : ℕ × ℕ → Prop
  selects : PrimrecPred active
  lists : ∀ n a, a ∈ (c n).inputs ↔ ∃ i, active (n,i) ∧ input (n,i) = a
  premises : Effective input
  conclusion : Effective fun n => (c n).output

theorem at_all (c : Law) :
    (∀ r, c.inputs.Forall (Atom.meaning (assign r)) → c.output.meaning (assign r)) ↔
    c.valid := by
  refine ⟨fun h σ i => ?_,fun h r => h _⟩
  let n := max (Law.size c.inputs) c.output.width
  obtain ⟨R,u⟩ := Profile.realize_onto (env n σ)
  have a := (forall_asSet_iff (p := fun S =>
    c.inputs.Forall (Atom.meaning (valuation (realize S))) →
    c.output.meaning (valuation (realize S)))).mp h R
  rw [u,Law.recover _ _ (le_max_left ..),Atom.bounded _ _ (le_max_right ..)] at a
  exact a i

theorem upper {c : ℕ → Law} (d : Presentation c) : Coanalytic fun n => (c n).valid := by
  have a := ((Arithmetical.ofPrimrecPred d.selects).imp (arithmetic d.premises)).all
  have p : Arithmetical fun r n => (c n).inputs.Forall (Atom.meaning (assign r)) := by
    apply a.congr
    intro r n
    rw [List.forall_iff_forall_mem]
    constructor
    · intro h x m
      obtain ⟨i,k,rfl⟩ := (d.lists _ _).mp m
      exact h i k
    exact fun h i k => h _ ((d.lists _ _).mpr ⟨i,k,rfl⟩)
  exact ((p.imp (arithmetic d.conclusion)).allSequences).congr fun n => at_all (c n)

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
