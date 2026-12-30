module

public import Hstar.Oracle.WorkCenterClosure
public import Hstar.Oracle.WorkExtension
import Hstar.Oracle.WorkCenterBound
import Hstar.Oracle.WorkSpelling

/-! # Native recognition, order and negative evidence in the Boolean center
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Center
open MaskStream
local notation "E" => floorTerm
local notation "U" => allTerm
local notation "F" => canonicalize
local notation "ic" => Completion.embed (Algebra.denote Term.identity)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)

def endpoints : Bundle :=
  [ground ⟨[],.eq (F ▹ BOT) E⟩,ground ⟨[],.eq (F ▹ I) U⟩,ground ⟨[],.eq (Y ▹ F) E⟩,
   ground ⟨[],.le E U⟩,ground ⟨[],.le U I⟩,ground ⟨[],.eq (F ▹ E) E⟩,
   ground ⟨[],.eq (F ▹ U) U⟩]

theorem endpoints_ok : Certified endpoints := by
  unfold endpoints
  iterate 7 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ _; simp only [ground,Claim.True,value_app,all_eq,floor_exact,
    DataTerms.value_bot,show v(I) = ic from rfl,show v(Y) = yc from rfl]
  · exact floor_at
  · exact all_at
  · exact least
  · exact floor_top
  · exact name_le _
  · rw [exact (floor_top.trans (name_le _)),seen_floor,region_empty]
  rw [exact (name_le _),seen_all,region_all]

def normalize : Bundle :=
  [one fun x => ⟨[.le x I],.le (F ▹ x) U⟩,
   one fun x => ⟨[.le x I],.eq (F ▹ (F ▹ x)) (F ▹ x)⟩,
   one fun x => ⟨[.le x I],.eq (F ▹ (x ◆ U)) (F ▹ x)⟩,
   one fun x => ⟨[.le x U],.le x (F ▹ x)⟩,
   one fun x => ⟨[.le x U],.eq (hull ▹ x) (F ▹ x)⟩,
   two fun x y => ⟨[.le x I,.le y I],.eq (F ▹ (x.join y)) ((F ▹ x).join (F ▹ y))⟩,
   two fun x y => ⟨[.le x I,.le y I],.eq (F ▹ (x ◆ y)) ((F ▹ x) ◆ (F ▹ y))⟩]

theorem normalize_ok : Certified normalize := by
  unfold normalize
  iterate 7 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ h; simp only [one,two,List.Forall,Claim.True,value_app,join_value,
    value_comp,all_eq,show v(I) = ic from rfl] at h ⊢
  · exact (range h).1
  · exact (range h).2
  · exact forget h
  · exact inside h
  · exact (restricted h).trans (exact (h.trans (name_le _))).symm
  · exact preserves_join h.1 h.2
  exact preserves_meet h.1 h.2

def complements : Bundle :=
  [two fun x y => ⟨[.eq (x.join y) U,.le (x ◆ y) E],.eq (F ▹ x) (Term.join E x)⟩,
   two fun x y => ⟨[.eq (x.join y) U,.eq (x ◆ y) E],.eq (F ▹ x) x⟩,
   two fun x y => ⟨[.le x U,.le y U,.le (x ◆ y) E],.eq ((F ▹ x) ◆ (F ▹ y)) E⟩,
   two fun x y => ⟨[.le x U,.le y U,.eq ((F ▹ x) ◆ (F ▹ y)) E],.le (x ◆ y) E⟩,
   two fun x y => ⟨[.le x U,.eq (F ▹ y) y,.nle (F ▹ x) y],.nle x y⟩]

theorem complements_ok : Certified complements := by
  unfold complements
  iterate 5 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ h; simp only [two,List.Forall,Claim.True,value_app,join_value,
    value_comp,all_eq,floor_exact] at h ⊢
  · exact force h.1 h.2
  · exact (force h.1 h.2.le).trans (sup_eq_right.mpr (Complements.lower h))
  · exact (disjoint h.1 h.2.1).mp h.2.2
  · exact (disjoint h.1 h.2.1).mpr h.2.2
  exact mt (compare h.1 h.2.1).mpr h.2.2

end Center

end Hstar.Observation.Completion.Reflection.Work
