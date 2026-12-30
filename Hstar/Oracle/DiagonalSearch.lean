module

public import Hstar.Oracle.DiagonalUniform
import Hstar.Oracle.DiagonalEnumeration
import Hstar.Oracle.DiagonalIndex

/-! # An enumerable carrier without a finite equality test

Give candidate i the row tagged by the pair (i, 0). Include the true
stream there and the first witnessed alternative, if any. Testing whether
a proposed witness is first is a bounded computation. Unused indices get
their own tags, so the enumeration has no repetitions.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open DataTerms Generation
local notation "BOT" => embed (⊥ : Behavior)

namespace Rows
open ClosedLambda PartrecCompiler QLess
local infixl:70 " ▹ " => Term.app
local notation "ap" => Behavior.app

def base (i : ℕ) := Term.pair ▹ numTerm i ▹ termOf limit
def other (i n : ℕ) :=
  Term.pair ▹ numTerm i ▹ (termOf (Cuts.iterateC step (alt 0)) ▹ numTerm n)

private theorem base_at (i n : ℕ) : value (base i) = embed (point i n true) := by
  change embed (Algebra.pair (Algebra.denote (numTerm i)) (Algebra.denote (termOf limit))) = _
  rw [denote_numTerm,denote_termOf,← Reach.numeral_eq]
  rfl

private theorem other_at (i n : ℕ) : value (other i n) = embed (point i n false) := by
  have e : (ap step)^[n] (alt 0) = alt n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,alt]
  change embed (Algebra.pair (Algebra.denote (numTerm i))
    (ap (Algebra.denote (termOf (Cuts.iterateC step (alt 0)))) (Algebra.denote (numTerm n)))) = _
  rw [denote_numTerm,denote_termOf,denote_numTerm,Cuts.iterateC_num,e,← Reach.numeral_eq]
  rfl

def tag (i : ℕ) := Nat.pair i 0

def hit (i m : ℕ) :=
  Found (encodeTerm (decodeSyntax i ▹ base (tag i) ▹ other (tag i) m.unpair.1)) m.unpair.2

def first (i m : ℕ) := hit i m ∧ ∀ j < m, ¬ hit i j

private theorem tag_prim : Primrec tag := Primrec₂.natPair.comp Primrec.id (Primrec.const 0)

private theorem base_prim : Primrec fun i => encodeTerm (base i) :=
  primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _) primrec_encodeNum)
    (Primrec.const _)

private theorem other_prim : Primrec₂ fun i (m : ℕ) => encodeTerm (other i m.unpair.1) :=
  primrec_appIndex.comp
    (primrec_appIndex.comp (Primrec.const _) (primrec_encodeNum.comp Primrec.fst))
    (primrec_appIndex.comp (Primrec.const _) (primrec_encodeNum.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))

private theorem hit_prim : PrimrecRel hit := by
  exact primrec_found.comp (primrec_appIndex.comp
    (primrec_appIndex.comp (Primrec.fst.of_eq fun i => (encode_decodeSyntax i.1).symm)
      (base_prim.comp (tag_prim.comp Primrec.fst)))
    (other_prim.comp (tag_prim.comp Primrec.fst) Primrec.snd))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))

private theorem first_prim : PrimrecRel first := by
  have h : PrimrecRel fun m i => ¬ hit i m :=
    (hit_prim.comp Primrec.snd Primrec.fst).not
  exact hit_prim.and (h.forall_lt.comp Primrec.snd Primrec.fst)

open Classical in
/-- A sequence of term names for the counterexample. -/
def names (n : ℕ) :=
  if n.unpair.2 ≠ 0 ∧ first n.unpair.1 (n.unpair.2 - 1)
    then other (tag n.unpair.1) (n.unpair.2 - 1).unpair.1 else base n

theorem names_prim : Primrec fun n => encodeTerm (names n) := by
  classical
  have l := Primrec.fst.comp Primrec.unpair
  have r := Primrec.snd.comp Primrec.unpair
  have h := Primrec.nat_sub.comp r (Primrec.const 1)
  simp only [names,apply_ite encodeTerm]
  exact Primrec.ite (((Primrec.eq.comp r (Primrec.const 0)).not).and
    (first_prim.comp l h)) (other_prim.comp (tag_prim.comp l) h) base_prim

private theorem same_tag {i j m n : ℕ} {a b : Bool}
    (e : embed (point i m a) = embed (point j n b)) : i = j := by
  have h := congrArg (fun x => ap x (Algebra.denote Term.k)) (embedding.injective e)
  simp only [point,Behavior.pair_k_apply] at h
  exact tags.encode_injective h

private theorem apart {i j n : ℕ} : value (base i) ≠ value (other j n) := by
  rw [base_at i n,other_at]
  intro h
  have e := same_tag h
  subst j
  exact distinct i n h

theorem names_injective : Function.Injective (fun n => value (names n)) := by
  intro i j e
  dsimp only [names] at e
  split at e <;> split at e
  · next u v =>
      rw [other_at,other_at] at e
      have l := congrArg (fun n => n.unpair.1) (same_tag e)
      simp only [tag,Nat.unpair_pair] at l
      have b := v.2
      rw [← l] at b
      have m := le_of_not_gt fun h => u.2.2 _ h b.1
      have n := le_of_not_gt fun h => b.2 _ h u.2.1
      have r : i.unpair.2 = j.unpair.2 := by
        have := u.1
        have := v.1
        omega
      exact (Nat.pair_unpair i).symm.trans (by rw [l,r,Nat.pair_unpair])
  · exact (apart e.symm).elim
  · exact (apart e).elim
  rw [base_at i 0,base_at j 0] at e
  exact same_tag e

def data (x : Completion) := ∃ n, x = value (names n)

private theorem here (i : ℕ) : data (value (base (tag i))) :=
  ⟨tag i,by simp [names,tag]⟩

private theorem there {i m : ℕ} (h : first i m) : data (value (other (tag i) m.unpair.1)) :=
  ⟨Nat.pair i (m + 1),by simp [names,h]⟩

private theorem length_of_first (i : ℕ) :
    ∃ n, ∀ m, first i m → n = m.unpair.1 := by
  classical
  by_cases h : ∃ m, hit i m
  · refine ⟨(Nat.find h).unpair.1,fun m e => ?_⟩
    have a := Nat.find_min' h e.1
    have b : m ≤ Nat.find h := le_of_not_gt fun t => e.2 _ t (Nat.find_spec h)
    rw [le_antisymm a b]
  exact ⟨0,fun m e => (h ⟨m,e.1⟩).elim⟩

theorem local_selectors : FiniteSelectors data := by
  choose k u using length_of_first
  have inc : ∀ x, data x → carrier (fun j => k j.unpair.1) x := by
    rintro _ ⟨n,rfl⟩
    unfold names
    split
    next h =>
      refine ⟨tag n.unpair.1,false,?_⟩
      simp only [tag,Nat.unpair_pair,u _ _ h.2,other_at]
    exact ⟨n,true,base_at _ _⟩
  intro x hx
  obtain ⟨p,e,z⟩ := selectors _ x (inc x hx)
  exact ⟨p,e,fun y hy => z y (inc y hy)⟩

private theorem hit_iff (i n : ℕ) :
    (∃ e, hit i (Nat.pair n e)) ↔
      app (app (value (decodeSyntax i)) (value (base (tag i)))) (value (other (tag i) n)) ≠ BOT := by
  simp only [hit,Nat.unpair_pair,← converges_iff_found,Behavior.converges_iff_ne_bot,
    ← Behavior.denote_eq,← value_app]
  exact ⟨fun h e => h (embedding.injective e),fun h e => h (congrArg embed e)⟩

theorem no_test (t : Term) : ¬ Detects data (value t) := by
  classical
  obtain ⟨i,rfl⟩ : ∃ i, t = decodeSyntax i := ⟨_,(decode_encodeSyntax _).symm⟩
  intro d
  have live := fun e => (d _ _ (here i) (here i)).mp e rfl
  obtain ⟨n,v⟩ := length (value (decodeSyntax i)) (tag i)
  rw [← base_at,← other_at] at v
  obtain ⟨e,w⟩ := (hit_iff i n).mpr (mt v live)
  have h : ∃ m, hit i m := ⟨_,w⟩
  let m := Nat.find h
  have u : first i m := ⟨Nat.find_spec h,fun j hj => Nat.find_min h hj⟩
  have z := (hit_iff i m.unpair.1).mp ⟨m.unpair.2,by rw [Nat.pair_unpair]; exact u.1⟩
  apply z
  apply (d _ _ (here i) (there u)).mpr
  rw [base_at (tag i) m.unpair.1,other_at]
  exact distinct _ _

/-- The syntax listing is primitive recursive and injective on values,
but its inverse on the carrier is not a finite program. -/
theorem no_decoder :
    ¬ ∃ p, ∀ n, app (value p) (value (names n)) = embed (num n) := by
  intro h
  obtain ⟨t,d⟩ := (index_iff names_prim.to_comp names_injective).mpr h
  exact no_test t d.detects

end Rows

/-- Finite enumeration of a carrier by callbacks is compatible with
pointwise finite selection and failure of every finite binary test. -/
theorem no_finite_uniform :
    ∃ D, (∀ x, D x → ∃ t, value t = x) ∧ (∃ e, Enumerates D (value e)) ∧
      (∃ s, Certified D s) ∧ ¬ ∃ t, Detects D (value t) := by
  refine ⟨Rows.data,?_,enumerate_names Rows.names_prim.to_comp,
    exists_iff_finite_selectors.mpr Rows.local_selectors,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨Rows.names i,rfl⟩
  exact fun ⟨t,h⟩ => Rows.no_test t h

end Hstar.Observation.Completion.Diagonal
