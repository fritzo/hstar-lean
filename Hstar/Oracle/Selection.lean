module

public import Hstar.Oracle.ArithmeticFormula
public import Hstar.Oracle.QLessTrees
import Hstar.Oracle.Strength
public import Mathlib.SetTheory.Ordinal.Rank

/-! # Effective selection of numerical witnesses -/

@[expose] public noncomputable section

namespace Hstar.EffectiveHierarchy

open QLess
open Arithmetical (asSet)

/-- An arithmetical test monotone in the comparison table. This presentation
lets numerical quantifiers share the same set parameter. -/
def Positive {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ q : Set Nat → α → Prop, (Arithmetical fun x a => q (asSet x) a) ∧
    (∀ {R S : Set Nat}, R ⊆ S → ∀ a, q R a → q S a) ∧ ∀ a, P a ↔ q Trees.tableIndex a

namespace Positive

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem coanalytic {P : Nat → Prop} (h : Positive P) : Coanalytic P := by
  obtain ⟨q, ha, hm, he⟩ := h
  apply coanalytic_of_closedTable (q := q) ha
  intro n
  rw [he]
  exact ⟨fun hn R hr => hm (fun k hk =>
    (mem_tableIndex_iff_forall_arithmetic_closed k).mp hk R hr) n hn,
    fun hn => hn _ fun _ => arithmeticStep_tableIndex⟩

theorem ofCoanalytic {P : Nat → Prop} (h : Coanalytic P) : Positive P := by
  obtain ⟨f, hf, he⟩ := coanalytic_reduces_to_tableIndex h
  exact ⟨fun R a => f a ∈ R, Arithmetical.query hf, fun hs _ h => hs h, fun a => (he a).symm⟩

theorem arith {P : α → Prop} (h : Arithmetical fun _ a => P a) : Positive P :=
  ⟨fun _ => P, h, fun _ _ => id, fun _ => Iff.rfl⟩

theorem comp [Inhabited β] {P : α → Prop} (h : Positive P) {f : β → α}
    (hf : Primrec f) : Positive fun b => P (f b) := by
  obtain ⟨q, ha, hm, he⟩ := h
  exact ⟨fun R b => q R (f b), ha.comp hf, fun hs b => hm hs (f b), fun b => he (f b)⟩

theorem congr {P Q : α → Prop} (h : Positive P) (e : ∀ a, P a ↔ Q a) : Positive Q :=
  (funext fun a => propext (e a)) ▸ h

theorem conj {P Q : α → Prop} (h : Positive P) (g : Positive Q) :
    Positive fun a => P a ∧ Q a := by
  obtain ⟨p, hp, mp, ep⟩ := h
  obtain ⟨q, hq, mq, eq⟩ := g
  exact ⟨fun R a => p R a ∧ q R a, hp.conj hq, fun hs a => And.imp (mp hs a) (mq hs a),
    fun a => and_congr (ep a) (eq a)⟩

theorem disj {P Q : α → Prop} (h : Positive P) (g : Positive Q) :
    Positive fun a => P a ∨ Q a := by
  obtain ⟨p, hp, mp, ep⟩ := h
  obtain ⟨q, hq, mq, eq⟩ := g
  exact ⟨fun R a => p R a ∨ q R a, (hp.neg.imp hq).congr fun _ _ => by simp [imp_iff_not_or],
    fun hs a => Or.imp (mp hs a) (mq hs a), fun a => or_congr (ep a) (eq a)⟩

theorem all [Inhabited β] {P : α × β → Prop} (h : Positive P) :
    Positive fun a => ∀ b, P (a, b) := by
  obtain ⟨q, ha, hm, he⟩ := h
  exact ⟨fun R a => ∀ b, q R (a, b), ha.all, fun hs a h b => hm hs (a, b) (h b),
    fun a => forall_congr' fun b => he (a, b)⟩

theorem ex [Inhabited β] {P : α × β → Prop} (h : Positive P) :
    Positive fun a => ∃ b, P (a, b) := by
  obtain ⟨q, ha, hm, he⟩ := h
  exact ⟨fun R a => ∃ b, q R (a, b), ha.ex, fun hs a => Exists.imp fun b => hm hs (a, b),
    fun a => exists_congr fun b => he (a, b)⟩

end Positive

namespace RankComparison

variable (r : Nat → Nat → Prop)

/-- A well-founded left node beats any ill-founded right node. -/
def Below (a b : Nat) : Prop := ∃ ha : Acc r a, ∀ hb : Acc r b, ha.rank ≤ hb.rank

def Closed (S : Set Nat) : Prop :=
  ∀ a b, (∀ i, r i a → ∃ j, r j b ∧ Nat.pair i j ∈ S) → Nat.pair a b ∈ S

theorem strict_iff (a b : Nat) :
    (∃ j, r j b ∧ Below r a j) ↔ ∃ ha : Acc r a, ∀ hb : Acc r b, ha.rank < hb.rank := by
  constructor
  · rintro ⟨j, hj, ha, h⟩
    exact ⟨ha, fun hb => (h (hb.inv hj)).trans_lt (hb.rank_lt_of_rel hj)⟩
  · rintro ⟨ha, h⟩
    by_cases hb : Acc r b
    · have lt := h hb
      rw [hb.rank_eq, Ordinal.lt_iSup_iff] at lt
      obtain ⟨⟨j, hj⟩, ht⟩ := lt
      exact ⟨j, hj, ha, fun _ => Order.lt_succ_iff.mp ht⟩
    · have hx : ∃ j, r j b ∧ ¬ Acc r j := by
        by_contra! hn
        exact hb (.intro b hn)
      obtain ⟨j, hj, hn⟩ := hx
      exact ⟨j, hj, ha, fun h => (hn h).elim⟩

theorem below_iff (a b : Nat) : Below r a b ↔ ∀ S, Closed r S → Nat.pair a b ∈ S := by
  constructor
  · rintro ⟨ha, h⟩ S hs
    induction ha generalizing b with
    | intro a f ih =>
      apply hs
      intro i hi
      obtain ⟨j, hj, _, le⟩ := (strict_iff r i b).mpr
        ⟨f i hi, fun hb => ((Acc.intro a f).rank_lt_of_rel hi).trans_le (h hb)⟩
      exact ⟨j, hj, ih i hi j le⟩
  · intro h
    let S : Set Nat := {k | Below r k.unpair.1 k.unpair.2}
    have hs : Closed r S := by
      intro x y hxy
      simp only [S, Set.mem_ofPred_eq, Nat.unpair_pair] at hxy ⊢
      have hh := fun i hi => (strict_iff r i y).mp (hxy i hi)
      have hx := Acc.intro x fun i hi => (hh i hi).choose
      refine ⟨hx, fun hy => ?_⟩
      rw [hx.rank_eq]
      exact Ordinal.iSup_le fun i => Order.succ_le_iff.mpr ((hh i.1 i.2).choose_spec hy)
    simpa only [S, Set.mem_ofPred_eq, Nat.unpair_pair] using h S hs

variable {r}

theorem closed_arith (hr : PrimrecRel r) :
    Arithmetical fun x (_ : Nat) => Closed r (asSet x) := by
  have step : Arithmetical fun x (p : (Nat × Nat) × Nat) =>
      ∀ i, r i p.1.2 → ∃ j, r j p.2 ∧ Nat.pair i j ∈ asSet x := by
    refine Arithmetical.all (p := fun x (p : ((Nat × Nat) × Nat) × Nat) => r p.2 p.1.1.2 → ∃ j, r j p.1.2 ∧ Nat.pair p.2 j ∈ asSet x) ?_
    apply Arithmetical.imp
    · exact Arithmetical.ofPrimrecPred (hr.comp Primrec.snd
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    · refine Arithmetical.ex (p := fun x (p : (((Nat × Nat) × Nat) × Nat) × Nat) => r p.2 p.1.1.2 ∧ Nat.pair p.1.2 p.2 ∈ asSet x) ?_
      exact (Arithmetical.ofPrimrecPred (hr.comp Primrec.snd
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).conj
          (Arithmetical.query (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact (step.imp (Arithmetical.query
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).all.all

theorem positive_below (hr : PrimrecRel r) : Positive fun p : Nat × Nat => Below r p.1 p.2 := by
  have hc : Coanalytic fun n => Below r n.unpair.1 n.unpair.2 := by
    refine ((closed_arith hr).imp (Arithmetical.query Primrec.id)).allSequences.congr fun n => ?_
    rw [below_iff, Nat.pair_unpair]
    exact forall_asSet_iff (p := fun R => Closed r R → n ∈ R)
  exact ((Positive.ofCoanalytic hc).comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).congr fun p => by
    simp only [Nat.unpair_pair]

/-- Minimize the accessibility rank and break ties by numerical index. -/
def Best (r : Nat → Nat → Prop) (f : Nat → Nat) (k : Nat) : Prop :=
  ∀ m, Below r (f k) (f m) ∧ (¬ m < k ∨ ∃ j, r j (f m) ∧ Below r (f k) j)

theorem best_exists {f : Nat → Nat} (h : ∃ k, Acc r (f k)) : ∃ k, Best r f k := by
  classical
  let S : Set Ordinal := {o | ∃ k, ∃ hk : Acc r (f k), hk.rank = o}
  obtain ⟨k, hk⟩ := h
  have hs : S.Nonempty := ⟨_, k, hk, rfl⟩
  let o := wellFounded_lt.min S hs
  have ho : ∃ i, ∃ hi : Acc r (f i), hi.rank = o := wellFounded_lt.min_mem S hs
  obtain ⟨hi, he⟩ := Nat.find_spec ho
  have lo (m) (hm : Acc r (f m)) : hi.rank ≤ hm.rank :=
    he.trans_le (le_of_not_gt (wellFounded_lt.not_lt_min S (show hm.rank ∈ S from ⟨m, hm, rfl⟩)))
  refine ⟨Nat.find ho, fun m => ⟨⟨hi, lo m⟩, or_iff_not_imp_left.mpr fun hlt => ?_⟩⟩
  apply (strict_iff r _ _).mpr
  exact ⟨hi, fun hm => (lo m hm).lt_of_ne fun eq =>
    hlt (not_lt.mpr (Nat.find_min' ho ⟨hm, eq.symm.trans he⟩))⟩

theorem best_unique {f : Nat → Nat} {k m} (hk : Best r f k) (hm : Best r f m) : k = m := by
  have le {i j} (hi : Best r f i) (hj : Best r f j) : i ≤ j := by
    by_contra! h
    obtain ⟨ha, lt⟩ := (strict_iff r _ _).mp ((hi j).2.resolve_left (not_not.mpr h))
    obtain ⟨hb, ge⟩ := (hj i).1
    exact (lt hb).not_ge (ge ha)
  exact le_antisymm (le hk hm) (le hm hk)

end RankComparison

open RankComparison

/-- Numerical selection for a total coanalytic relation. The selected
function is represented by a positive predicate on its input-output pairs. -/
theorem Positive.select {P : Nat × Nat → Prop} (hp : Positive P) (ht : ∀ n, ∃ k, P (n, k)) :
    ∃ f : Nat → Nat, (∀ n, P (n, f n)) ∧ Positive fun p : Nat × Nat => f p.1 = p.2 := by
  obtain ⟨e, root, he, hr, ha⟩ := (hp.comp Primrec.unpair).coanalytic.has_computable_accessibility
  let r (i j : Nat) := e (Nat.pair j i) = true
  let g (n k : Nat) := root (Nat.pair n k)
  have rel : PrimrecRel r :=
    Primrec.eq.comp (he.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst)) (Primrec.const true)
  have iffAcc (n k) : P (n, k) ↔ Acc r (g n k) := by
    simpa only [Nat.unpair_pair] using ha (Nat.pair n k)
  have hx (n) : ∃ k, Best r (g n) k := best_exists ((ht n).imp fun k => (iffAcc n k).mp)
  choose f hf using hx
  refine ⟨f, fun n => (iffAcc n _).mpr ((hf n (f n)).1.choose), ?_⟩
  have hleft : Primrec fun a : (Nat × Nat) × Nat => g a.1.1 a.1.2 :=
    hr.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
  have hright : Primrec fun a : (Nat × Nat) × Nat => g a.1.1 a.2 :=
    hr.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have ge : Positive fun a : (Nat × Nat) × Nat => ¬ a.2 < a.1.2 :=
    Positive.arith (Arithmetical.ofPrimrecPred
      (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).neg
  have edge : Positive fun a : ((Nat × Nat) × Nat) × Nat => r a.2 (g a.1.1.1 a.1.2) :=
    Positive.arith (Arithmetical.ofPrimrecPred (rel.comp Primrec.snd (hright.comp Primrec.fst)))
  have le := positive_below rel
  have lt := (edge.conj (le.comp ((hleft.comp Primrec.fst).pair Primrec.snd))).ex
  refine ((le.comp (hleft.pair hright)).conj (ge.disj lt)).all.congr fun a => ?_
  change Best r (g a.1) a.2 ↔ f a.1 = a.2
  exact ⟨best_unique (hf _), fun h => h ▸ hf a.1⟩

namespace Positive

variable {α β : Type} [Primcodable α] [Primcodable β] [Inhabited α] [Inhabited β]

theorem selectEncoded {P : α × β → Prop} (hp : Positive P) (ht : ∀ a, ∃ b, P (a, b)) :
    ∃ f : α → β, (∀ a, P (a, f a)) ∧ Positive fun p : α × β => f p.1 = p.2 := by
  let dec (γ : Type) [Primcodable γ] [Inhabited γ] (n : Nat) :=
    (Encodable.decode n : Option γ).getD default
  have hd (γ : Type) [Primcodable γ] [Inhabited γ] : Primrec (dec γ) :=
    Primrec.option_getD_default.comp Primrec.decode
  have he (γ : Type) [Primcodable γ] [Inhabited γ] (a : γ) : dec γ (Encodable.encode a) = a := by
    simp [dec]
  have h := hp.comp (((hd α).comp (Primrec.fst (β := Nat))).pair ((hd β).comp Primrec.snd))
  have total (n : Nat) : ∃ m, P (dec α n, dec β m) := by
    obtain ⟨b, hb⟩ := ht (dec α n)
    exact ⟨Encodable.encode b, by rwa [he]⟩
  obtain ⟨f, hf, hg⟩ := h.select total
  refine ⟨fun a => dec β (f (Encodable.encode a)), fun a => ?_, ?_⟩
  · simpa only [he] using hf (Encodable.encode a)
  · have eq : Positive fun p : (α × β) × Nat => dec β p.2 = p.1.2 :=
      arith (Arithmetical.ofPrimrecPred (Primrec.eq.comp ((hd β).comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
    exact ((hg.comp ((Primrec.encode.comp (Primrec.fst.comp Primrec.fst)).pair
      Primrec.snd)).conj eq).ex.congr fun p => by simp

end Positive

end Hstar.EffectiveHierarchy
