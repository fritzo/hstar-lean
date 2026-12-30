module

public import Hstar.Oracle.WorkRuleHard
import Hstar.Oracle.HyperarithmeticalSupport

/-! # Validity on all finite instances is strictly weaker than completed validity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Hstar.QLess Hstar.PartrecCompiler Hstar.EffectiveHierarchy
open DataTerms (value)
local infixl:70 " ▹ " => Term.app

section
variable {α : Type} [Primcodable α]

theorem order_arith {f g : α → Term} (i : Primrec fun x => encodeTerm (f x))
    (j : Primrec fun x => encodeTerm (g x)) :
    Arithmetical fun _ x => value (f x) ≤ value (g x) := by
  apply ((Profile.hit_arith (i.comp Primrec.fst) Primrec.snd).imp
    (Profile.hit_arith (j.comp Primrec.fst) Primrec.snd)).all.congr
  intro r x
  simp only [Profile.hit_iff,Profile.val_encode]
  exact (Profile.below_iff (Algebra.denote (f x)) (value (g x))).symm

theorem equality_arith {f g : α → Term} (i : Primrec fun x => encodeTerm (f x))
    (j : Primrec fun x => encodeTerm (g x)) :
    Arithmetical fun _ x => value (f x) = value (g x) :=
  ((order_arith i j).conj (order_arith j i)).congr fun _ _ => le_antisymm_iff.symm

end

def finite (e : Behavior) (n : ℕ) :=
  ∀ x : Term, value (projection ▹ x) ≤ value (transfer e ▹ x) →
    value (x ▹ numTerm n) = value .bottom

theorem finite_iff (e : Behavior) (n : ℕ) :
    finite e n ↔ Certified [(treeLaw e n).family] := by
  constructor
  · intro i k m σ h
    obtain rfl := List.mem_singleton.mp m
    exact i (σ 0) h
  exact fun i x h => i _ (.head _) (fun _ => x) h

theorem finite_arith (e : Behavior) : Arithmetical fun _ n => finite e n := by
  have i : Primrec (fun p : ℕ × ℕ => encodeTerm (decodeSyntax p.2)) := by
    simp only [encode_decodeSyntax]
    exact Primrec.snd
  have a (x : Term) : Primrec (fun p : ℕ × ℕ => encodeTerm (x ▹ decodeSyntax p.2)) :=
    primrec_appIndex.comp (Primrec.const _) i
  have b : Primrec (fun p : ℕ × ℕ => encodeTerm (decodeSyntax p.2 ▹ numTerm p.1)) :=
    primrec_appIndex.comp i (primrec_encodeNum.comp Primrec.fst)
  have h := (order_arith (a projection) (a (transfer e))).imp
    (equality_arith b (g := fun _ => .bottom) (Primrec.const _))
  apply h.all.congr
  intro _ n
  exact ⟨fun k x => by simpa only [decode_encodeSyntax] using k (encodeTerm x),
    fun k m => k (decodeSyntax m)⟩

theorem finite_of_valid {e : Behavior} {n : ℕ} (h : (treeLaw e n).valid) : finite e n := by
  intro x hx
  rw [DataTerms.value_app,DataTerms.value_app] at hx
  rw [DataTerms.value_app,DataTerms.value_bot,show value (numTerm n) = _ from
    congrArg Completion.embed (denote_numTerm n)]
  exact (root_at n (fun _ => value x)).mp (h _ ((premise_at _ _).mpr hx))

theorem misses {p : ℕ → Prop} (h : Complete p) {q : ℕ → Prop}
    (u : Arithmetical fun _ i => q i) : ¬ ∀ n, p n ↔ q n := by
  intro j
  obtain ⟨f,hf,e⟩ := h.2 _ tableIndex_coanalytic
  apply tableIndex_not_hyperarithmetical
  exact ⟨tableIndex_coanalytic,(u.comp hf).neg.allSequences.congr fun n => by
    simp only [← j,e,forall_const]⟩

/-- All finite substitutions can pass even when the universal certificate is false. -/
theorem gap : ∃ c : Law, Certified [c.family] ∧ ¬ c.certificate.True := by
  obtain ⟨e,h⟩ := hard
  by_contra! k
  apply misses h (finite_arith e)
  exact fun n => ⟨finite_of_valid,fun z =>
    (Law.exact_meaning _).mp (k _ ((finite_iff _ _).mp z))⟩

theorem incomplete {p q : ℕ → Prop} (h : Complete p)
    (u : Arithmetical fun _ i => q i) (s : ∀ i, q i → p i) : ∃ i, p i ∧ ¬ q i := by
  by_contra! k
  exact misses h u fun i => ⟨k i,s i⟩

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
