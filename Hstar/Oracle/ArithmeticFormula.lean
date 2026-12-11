module

public import Hstar.Oracle.EffectiveTree

/-! # Constructing arithmetical matrices

Primitive recursive functions and predicates, oracle queries, and
numerical quantification compose inside the formula language. A type
with a primitive recursive encoding can be used as a numerical index.
-/

@[expose] public noncomputable section

namespace Hstar.EffectiveHierarchy

/-- Substitute a primitive recursive function for the numerical input. -/
def Formula.reindex (f : Nat → Nat) (hf : Primrec f) : Formula → Formula
  | .atom c => .atom (c.reindex f Prod.snd hf Primrec.snd)
  | .neg p => .neg (p.reindex f hf)
  | .conj p q => .conj (p.reindex f hf) (q.reindex f hf)
  | .all p => .all (p.reindex (fun n => Nat.pair (f n.unpair.1) n.unpair.2)
      (Primrec₂.natPair.comp (hf.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)))
  | .ex p => .ex (p.reindex (fun n => Nat.pair (f n.unpair.1) n.unpair.2)
      (Primrec₂.natPair.comp (hf.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)))

theorem Formula.holds_reindex (p : Formula) (f : Nat → Nat) (hf : Primrec f)
    (x : Nat → Nat) (n : Nat) : (p.reindex f hf).holds x n ↔ p.holds x (f n) := by
  induction p generalizing f n with
  | atom c => simp only [reindex, holds, LocalTest.eval_reindex]
  | neg p ih => simp only [reindex, holds, ih]
  | conj p q ihp ihq => simp only [reindex, holds, ihp, ihq]
  | all p ih => simp only [reindex, holds, ih, Nat.unpair_pair]
  | ex p ih => simp only [reindex, holds, ih, Nat.unpair_pair]

/-- Arithmetic on an explicitly encoded numerical domain. -/
def Arithmetical {α : Type*} [Primcodable α] (p : (Nat → Nat) → α → Prop) : Prop :=
  ∃ f : Formula, ∀ x a, f.holds x (Encodable.encode a) ↔ p x a

namespace Arithmetical

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem congr {p q : (Nat → Nat) → α → Prop} (hp : Arithmetical p)
    (h : ∀ x a, p x a ↔ q x a) : Arithmetical q := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨f, fun x a => (hf x a).trans (h x a)⟩

theorem ofPrimrecPred {p : α → Prop} (hp : PrimrecPred p) :
    Arithmetical fun _ a => p a := by
  classical
  let test (n : Nat) : Bool := Option.casesOn (Encodable.decode n : Option α) false (fun a => decide (p a))
  have hc : Primrec test :=
    Primrec.option_casesOn Primrec.decode (Primrec.const false) (hp.decide.comp Primrec.snd).to₂
  refine ⟨.atom ⟨fun _ => [], fun t => test t.1, Primrec.const [], hc.comp Primrec.fst⟩, fun _ a => ?_⟩
  simp [test, Formula.holds, LocalTest.eval]

/-- The set represented by a sequence has a member wherever its value is
nonzero. -/
def asSet (x : Nat → Nat) : Set Nat := {k | x k ≠ 0}

theorem query {f : α → Nat} (hf : Primrec f) : Arithmetical fun x a => f a ∈ asSet x := by
  have hread : Primrec fun n : Nat => ((Encodable.decode n : Option α).map f).toList :=
    Primrec.optionToList.comp (Primrec.option_map Primrec.decode (hf.comp Primrec.snd).to₂)
  have htest : Primrec (fun p : Nat × List Nat => !(p.2.getD 0 0 == 0)) :=
    Primrec.not.comp (Primrec.beq.comp
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)) (Primrec.const 0))
  refine ⟨.atom ⟨fun n => ((Encodable.decode n : Option α).map f).toList,
    fun p => !(p.2.getD 0 0 == 0), hread, htest⟩, fun x a => ?_⟩
  simp [Formula.holds, LocalTest.eval, asSet]

theorem comp [Inhabited α] {p : (Nat → Nat) → β → Prop} (hp : Arithmetical p)
    {f : α → β} (hf : Primrec f) : Arithmetical fun x a => p x (f a) := by
  obtain ⟨g, hg⟩ := hp
  have h : Primrec fun n => Encodable.encode (f ((Encodable.decode n : Option α).getD default)) :=
    Primrec.encode.comp (hf.comp (Primrec.option_getD_default.comp Primrec.decode))
  refine ⟨g.reindex _ h, fun x a => ?_⟩
  simpa only [Formula.holds_reindex, Encodable.encodek, Option.getD_some] using hg x (f a)

theorem neg {p : (Nat → Nat) → α → Prop} (hp : Arithmetical p) : Arithmetical fun x a => ¬ p x a := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨.neg f, fun x a => not_congr (hf x a)⟩

theorem conj {p q : (Nat → Nat) → α → Prop} (hp : Arithmetical p) (hq : Arithmetical q) :
    Arithmetical fun x a => p x a ∧ q x a := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  exact ⟨.conj f g, fun x a => and_congr (hf x a) (hg x a)⟩

theorem imp {p q : (Nat → Nat) → α → Prop} (hp : Arithmetical p) (hq : Arithmetical q) :
    Arithmetical fun x a => p x a → q x a := by
  classical
  exact (hp.conj hq.neg).neg.congr fun _ _ => by simp [not_and]

theorem iff {p q : (Nat → Nat) → α → Prop} (hp : Arithmetical p) (hq : Arithmetical q) :
    Arithmetical fun x a => p x a ↔ q x a :=
  ((hp.imp hq).conj (hq.imp hp)).congr fun _ _ => iff_def.symm

private def binderInput (β : Type*) [Primcodable β] [Inhabited β] (i : Nat) : Nat :=
  Nat.pair i.unpair.1 (Encodable.encode ((Encodable.decode i.unpair.2 : Option β).getD default))

private theorem primrec_binderInput [Inhabited β] : Primrec (binderInput β) :=
  Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.encode.comp (Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))))

theorem all [Inhabited β] {p : (Nat → Nat) → α × β → Prop} (hp : Arithmetical p) :
    Arithmetical fun x a => ∀ b, p x (a, b) := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨.all (f.reindex (binderInput β) primrec_binderInput), fun x a => ?_⟩
  simp only [Formula.holds, Formula.holds_reindex, binderInput, Nat.unpair_pair, ← Encodable.encode_prod_val, hf]
  exact ⟨fun h b => by simpa only [Encodable.encodek, Option.getD_some] using h (Encodable.encode b),
    fun h _ => h _⟩

theorem ex [Inhabited β] {p : (Nat → Nat) → α × β → Prop} (hp : Arithmetical p) :
    Arithmetical fun x a => ∃ b, p x (a, b) := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨.ex (f.reindex (binderInput β) primrec_binderInput), fun x a => ?_⟩
  simp only [Formula.holds, Formula.holds_reindex, binderInput, Nat.unpair_pair, ← Encodable.encode_prod_val, hf]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨b, hb⟩ =>
    ⟨Encodable.encode b, by simpa only [Encodable.encodek, Option.getD_some] using hb⟩⟩

theorem forallMem [Inhabited β] {p : (Nat → Nat) → α × β → Prop} (hp : Arithmetical p)
    {l : α → List β} (hl : Primrec l) : Arithmetical fun x a => ∀ b ∈ l a, p x (a, b) := by
  have hm : PrimrecRel (fun (xs : List β) b => b ∈ xs) :=
    (Primrec.eq : PrimrecRel (@Eq β)).exists_mem_list.of_eq fun _ _ => by simp
  exact ((ofPrimrecPred (hm.comp (hl.comp Primrec.fst) Primrec.snd)).imp hp).all

theorem allSequences {p : (Nat → Nat) → Nat → Prop} (hp : Arithmetical p) :
    Coanalytic fun a => ∀ x, p x a := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨f, fun n => forall_congr' fun x => (hf x n).symm⟩

end Arithmetical

theorem forall_asSet_iff {p : Set Nat → Prop} : (∀ x, p (Arithmetical.asSet x)) ↔ ∀ R, p R := by
  classical
  refine ⟨fun h R => ?_, fun h x => h _⟩
  have he : Arithmetical.asSet (fun i => if i ∈ R then 1 else 0) = R := by
    ext i
    by_cases hi : i ∈ R <;> simp [Arithmetical.asSet, hi]
  simpa only [he] using h (fun i => if i ∈ R then 1 else 0)

end Hstar.EffectiveHierarchy
