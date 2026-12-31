module

public import Hstar.Oracle.StreamTransfer
public import Hstar.Oracle.ScottListArrow
public import Hstar.Oracle.ListCasesByLength
import Hstar.Oracle.CompletedOrder

/-! # One arrow above ordinary list maps defeats even completed existential certificates -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => Term.identity

open PartrecCompiler (num)
open Discovery (Positive Readings Over)

def byLength := lookup fun n => embed (num n)

variable {X Z : Set Completion} {a : Completion}

theorem read_maps (h : a ∈ X) (j : Z.Nonempty) :
    Readings (maps (lists X) (lists Z)) (fun n => byLength ○ coord a n) := by
  have k := full_power (Z := lists Z) h
  constructor
  · intro f m
    have e (i : ℕ) : ∃ n, (byLength ○ coord a i) •ₐ f = embed (num n) := by
      obtain ⟨xs,_,v⟩ := k.total f m i
      refine ⟨xs.length,?_⟩
      rw [comp_apply,v,byLength,lookup_at]
    exact Classical.axiomOfChoice e
  intro t
  obtain ⟨z,p⟩ := j
  obtain ⟨u,m,v⟩ := k.full (fun n => encode (List.replicate (t n) z)) (by
    intro n
    refine ⟨_,?_,rfl⟩
    intro c i
    exact (List.mem_replicate.mp i).2.symm ▸ p)
  refine ⟨u,m,fun i => ?_⟩
  rw [comp_apply,v,byLength,lookup_at,List.length_replicate]

theorem no_certificate (h : X.Nonempty) (j : Z.Nonempty) :
    ¬ Positive (Over (maps (lists X) (lists Z)) (· = value I)) := by
  obtain ⟨_,m⟩ := h
  exact Discovery.transfer (read_maps m j) rfl
    (fun i => Plotkin.idB_ne_bot (embedding.injective i.symm))

end Hstar.Observation.Completion.ScottData
