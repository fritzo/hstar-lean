module

public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.DiagonalTest
import Hstar.Oracle.DiagonalEnumeration
import Hstar.Oracle.DiagonalImage
import Hstar.Oracle.DiagonalSelectors

/-! # Recognizing indices of a computably named sequence -/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms ClosedLambda PartrecCompiler

private def numbers (x : Completion) := ∃ i, x = embed (num i)

private theorem normal (i : ℕ) :
    DiscreteTestable.nat.encode i = num i := Reach.numeral_eq i

private theorem number_test : ∃ t, Certified numbers (value t) := by
  refine ⟨termOf DiscreteTestable.nat.eq,certified_iff.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [value,denote_termOf,← normal,app_embed]
  refine ⟨?_,?_⟩
  · rw [app_embed,DiscreteTestable.nat.eq_encode,ite_eq_left rfl]
  rintro _ ⟨j,rfl⟩ h
  rw [← normal] at h
  rw [← normal,app_embed,DiscreteTestable.nat.eq_encode,ite_eq_right (fun e : i = j => h (e ▸ rfl))]

private theorem number_enum : ∃ e, Enumerates numbers (value e) := by
  have h : numbers = fun x => ∃ i, x = value (numTerm i) := by
    funext x
    simp only [numbers,value,denote_numTerm]
  rw [h]
  exact enumerate_names primrec_encodeNum.to_comp

/-- On an injective computable listing, a finite equality certificate
exists exactly when a single program recovers the Scott index. -/
theorem index_iff {g : ℕ → Term} (h : Computable fun i => encodeTerm (g i))
    (i : Function.Injective fun n => value (g n)) :
    (∃ t, Certified (fun x => ∃ n, x = value (g n)) (value t)) ↔
      ∃ p, ∀ n, app (value p) (value (g n)) = embed (num n) := by
  obtain ⟨e,a⟩ := number_enum
  obtain ⟨u,b⟩ := number_test
  obtain ⟨f,v⟩ := compile_names h
  have j : Set.InjOn (app (value f)) numbers := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ w
    rw [v,v] at w
    rw [i w]
  have eq : app (value f) '' numbers = fun x => ∃ n, x = value (g n) := by
    ext x
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,v n⟩
    rintro ⟨n,rfl⟩
    exact ⟨_,⟨n,rfl⟩,v n⟩
  rw [← eq,finite_image a b j]
  apply exists_congr
  intro p
  constructor
  · intro d n
    rw [← v]
    exact d ⟨n,rfl⟩
  rintro d _ ⟨n,rfl⟩
  rw [v,d]

end Hstar.Observation.Completion.Diagonal
