module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.ObservationProduct
public import Hstar.Oracle.ScottListDomain
import Hstar.Oracle.ListCasesByLength
import Hstar.Oracle.ListProductLimit

/-! # List function spaces have an equation for typing but can lack any observer -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "B" => Term.b

open TraceTest (Observes)
open Relabel (Equalizer)

def maps (X Z : Set Completion) := {f : Completion | Set.MapsTo (app f) X Z}

variable {X Z : Set Completion}

theorem arrow_eq {r : Term} (h : Observes X (value r)) (a b : Term) :
    maps X (Equalizer (value a) (value b)) =
      Equalizer (value (r ◆ (B ▹ a))) (value (r ◆ (B ▹ b))) := by
  ext f
  change (∀ x ∈ X, value a •ₐ (f •ₐ x) = value b •ₐ (f •ₐ x)) ↔
    value (r ◆ (B ▹ a)) •ₐ f = value (r ◆ (B ▹ b)) •ₐ f
  simp only [value_comp,comp_apply,h.eq,value_app,vb]

def coord (a : Completion) (n : ℕ) :=
  value C •ₐ value I •ₐ encode (List.replicate n a)

theorem coord_at (a f : Completion) (n : ℕ) :
    coord a n •ₐ f = f •ₐ encode (List.replicate n a) := by rw [coord,vc,vi]

theorem full_power {a : Completion} (h : a ∈ X) :
    Relabel.Cover.Product (maps (lists X) Z) (fun _ => Z) (coord a) := by
  constructor
  · intro f j n
    rw [coord_at]
    apply j
    refine ⟨_,?_,rfl⟩
    intro t i
    exact (List.mem_replicate.mp i).2.symm ▸ h
  intro y j
  refine ⟨lookup y,?_,?_⟩
  · rintro _ ⟨xs,_,rfl⟩
    rw [lookup_at]
    exact j _
  intro n
  rw [coord_at,lookup_at,List.length_replicate]

theorem no_power (h : X.Nonempty) (j : Z.Nonempty) (r : Completion) :
    ¬ Observes (maps (lists X) (lists Z)) r := by
  obtain ⟨a,m⟩ := h
  apply no_full j _ (full_power m)
  refine ⟨value K •ₐ value K,fun _ _ => ?_⟩
  rw [vk]
  exact ⟨[],by simp,rfl⟩

end Hstar.Observation.Completion.ScottData
