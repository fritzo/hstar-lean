module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.LayerScanTerms
import Hstar.Oracle.LayerScanCases
import Hstar.Oracle.LayerScanDomain

/-! # A single callback equation supplies recognition, induction and a power sort
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Generation.Layer
open Samples DataTerms
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)

namespace Shape

variable (a : Shape) {f k : Completion} {D : Set Completion}

def Check (f k : Completion) := Decoded (value a.callback) f k

theorem power (g : Generates a.layer f D) (d : a.Check f k) :
    (∀ P : Completion → Prop, ∃ p, ∀ x ∈ D, app k x ≤ p ↔ P x) ↔ BOT ∉ a.layer D := by
  have dec := (a.traverses.decoded_iff g).mp d
  constructor
  · intro h m
    obtain ⟨p,e⟩ := h fun _ => False
    apply (e _ (g.closed ⟨_,m,rfl⟩)).mp
    rw [dec _ m]
    exact embed_bot_le _
  intro live P
  obtain ⟨p,e⟩ := (a.names g (a.traverses.selectable g a.regular d)).mpr live
    (fun y => P (app f y))
  refine ⟨p,?_⟩
  rw [← g.unfold a.regular]
  rintro _ ⟨y,hy,rfl⟩
  rw [dec y hy]
  exact e y hy

theorem recursive_live (h : a.recursive) : BOT ∉ a.layer (carrier a.layer f) := by
  cases a with
  | atom => contradiction
  | slot => exact fun d => (generated monotone_id f).least ∅ (by simp) d
  | either _ _ =>
    rintro (⟨x,_,e⟩|⟨x,_,e⟩)
    · have w := Trees.cases_leaf (app (embed (Algebra.denote Term.k)) I) BOT x
      rw [e,Trees.casesOf,comp_apply,box_at,box_at,bot_apply,bot_apply] at w
      exact Plotkin.idB_ne_bot (embedding.injective ((k_apply _ _).symm.trans w.symm))
    have w := DataPrograms.cases_right BOT (app (embed (Algebra.denote Term.k)) I) x
    rw [e,Trees.casesOf,comp_apply,box_at,box_at,bot_apply,bot_apply] at w
    exact Plotkin.idB_ne_bot (embedding.injective ((k_apply _ _).symm.trans w.symm))
  | both _ _ =>
    rintro ⟨x,_,y,_,e⟩
    have w := pair_read (app (embed (Algebra.denote Term.k)) (app
      (embed (Algebra.denote Term.k)) I)) x y
    rw [← e,bot_apply,k_apply,k_apply] at w
    exact Plotkin.idB_ne_bot (embedding.injective w.symm)

theorem exact (d : a.Check f k) (h : a.recursive) :
    let s := scan (value a.callback) f k
    let A := carrier a.layer f
    Restriction s ∧ Guards A s ∧ (∀ x, Domain s x ↔ x ∈ A) ∧
    (∀ P : Completion → Prop, ∃ p, ∀ x ∈ A, app k x ≤ p ↔ P x) := by
  have g := generated a.regular.mono f
  exact ⟨scan_restriction a.traverses.positive d,a.traverses.order g d,
    a.traverses.recognizes g a.regular d,(a.power g d).mpr (a.recursive_live h)⟩

end Shape

end Generation.Layer

end Hstar.Observation.Completion
