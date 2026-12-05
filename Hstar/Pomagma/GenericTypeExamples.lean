module

public import Hstar.Pomagma.GenericTypes
public import Hstar.Num
public import Hstar.Prod
public import Hstar.Unit
public import Hstar.Bool
public import Hstar.Box
public import Hstar.Sum
import Hstar.Semi
import Hstar.Pomagma.Combinators

/-! Regression certificates for the comparison families in the named theory. -/

@[expose] public section

namespace Hstar.Pomagma.GenericTypes

open Observation (Behavior)
open Observation.Behavior

private theorem constant_case {qs : List Term} {y : Behavior} (c : Term)
    (hc : Term.app Term.k c ∈ qs) (hy : y = Algebra.denote c) :
    ∃ q ∈ qs, ∃ z, y = app (Algebra.denote q) z := by
  refine ⟨.app .k c, hc, Bot.bot, ?_⟩
  change y = app (app (Algebra.denote .k) (Algebra.denote c)) Bot.bot
  rwa [k_apply]

theorem unit_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .unitCast
      [.app .k .identity, .app .k .top])) := by
  apply rangeCover_of_families
  intro x
  rcases unitCast_range x with h | h
  · exact constant_case .identity (by simp) h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)

theorem semi_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .semiCandidate
      [.app .k .bottom, .app .k .identity, .app .k .top])) := by
  apply rangeCover_of_families
  intro x
  rw [denote_semiCandidate]
  rcases semiCandidate_range x with h | h | h
  · exact constant_case .bottom (by simp) (by rw [denote_bottom]; exact h)
  · exact constant_case .identity (by simp) h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)

theorem bool_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .boolCast
      [.app .k .top, .app .k .k, .app .k (.app .k .identity), .app .k .bottom])) := by
  apply rangeCover_of_families
  intro x
  rcases boolCast_range x with h | h | h | h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)
  · exact constant_case .k (by simp) h
  · exact constant_case (.app .k .identity) (by simp) h
  · exact constant_case .bottom (by simp) (h ▸ (by rw [denote_bottom]; exact boolCast_bot))

theorem boool_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .rawBoool
      [.app .k .bottom, .app .k .k, .app .k (.app .k .identity), .app .k .j, .app .k .top])) := by
  apply rangeCover_of_families
  intro x
  rcases rawBoool_range x with h | h | h | h | h
  · exact constant_case .bottom (by simp) (by rw [denote_bottom]; exact h)
  · exact constant_case .k (by simp) h
  · exact constant_case (.app .k .identity) (by simp) h
  · exact constant_case .j (by simp) h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)

theorem box_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .boxCast
      [.app .k .top, .box])) := by
  apply rangeCover_of_families
  intro x
  rcases boxCast_range x with h | h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)
  · exact ⟨.box, by simp, _, h⟩

theorem maybe_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .maybeCast
      [.app .k .top, .app .k .k, .inr, .app .k .bottom])) := by
  apply rangeCover_of_families
  intro x
  rcases maybeCast_range x with h | h | h | h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)
  · exact constant_case .k (by simp) h
  · exact ⟨.inr, by simp, _, h⟩
  · exact constant_case .bottom (by simp) (h ▸ (by rw [denote_bottom]; exact maybeCast_bot))

theorem sum_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .sumCast
      [.app .k .top, .inl, .inr, .app .k .bottom])) := by
  apply rangeCover_of_families
  intro x
  rcases sumCast_range x with h | h | h | h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)
  · exact ⟨.inl, by simp, _, h⟩
  · exact ⟨.inr, by simp, _, h⟩
  · exact constant_case .bottom (by simp) (h ▸ (by rw [denote_bottom]; exact sumCast_bot))

theorem prod_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .prodCast
      [.app .k .top, .prodDisambiguator])) := by
  apply rangeCover_of_families
  intro x
  rcases prodCast_range x with h | h
  · exact constant_case .top (by simp) (by rw [denote_top]; exact h)
  · exact ⟨.prodDisambiguator, by simp, app prodCast x, h.trans (prodDisambiguator_apply _).symm⟩

theorem num_cover :
    IsRangeCover (Algebra.denote (rangeCoverTerm .numCast
      [.app .k .bottom, .app .k .k, .numSucc])) := by
  apply rangeCover_of_families
  intro x
  rcases numCast_range x with h | h | h
  · exact constant_case .bottom (by simp) (h ▸ (by rw [denote_bottom]; exact numCast_bot))
  · exact constant_case .k (by simp) h
  · exact ⟨.numSucc, by simp, _, h⟩

private def twiceAtBottom : Behavior :=
  let atBottom := app (app (Algebra.denote .c) (Algebra.denote .identity)) Bot.bot
  Algebra.comp atBottom atBottom

private theorem twiceAtBottom_apply (x : Behavior) :
    app twiceAtBottom x = app (app x Bot.bot) Bot.bot := by
  simp only [twiceAtBottom, Behavior.comp_apply, tran_apply, Behavior.identity_apply]

/-- The numeral successor is an instance of a guarded constructor. -/
theorem num_succ_at_guard {x : Behavior} (ht : app numCast x = x)
    (he : app (app x Bot.bot) Bot.bot = Bot.bot) : app numSucc x = inr x := by
  have h := guarded_constructor (c := Algebra.denote .inr) (e := twiceAtBottom) ht
    ((twiceAtBottom_apply x).trans he)
  simp only [Behavior.comp_apply, ht, subs_apply, j_apply, twiceAtBottom_apply] at h
  rw [numSucc_apply, ht, numGuard_apply]
  exact h

end Hstar.Pomagma.GenericTypes
