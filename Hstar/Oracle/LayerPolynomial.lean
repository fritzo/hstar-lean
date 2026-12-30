module

public import Hstar.Oracle.GuardedLayers
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.SelectableTrees
import Hstar.Oracle.SumPrograms

/-! # Sums and products preserve the partial selectors needed for induction
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "L" => Trees.leaf
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

def sum (F G : Family) : Family := fun D =>
  app L '' F D ∪ app R '' G D

def product (F G : Family) : Family := fun D =>
  {x | ∃ u ∈ F D, ∃ v ∈ G D, x = pair u v}

variable {F G : Family}

theorem variable_regular : Regular id := ⟨monotone_id,fun _ => Set.Subset.rfl⟩

theorem constant_regular {D : Set Completion} (h : Selectable D) :
    Regular (fun _ => D) := ⟨monotone_const,fun _ => selectable_iff_exposed.mp h⟩

theorem singleton_regular (z : Completion) : Regular (fun _ => {z}) := by
  apply constant_regular
  intro x hx
  refine ⟨app K I,k_apply _ _,?_⟩
  intro y hy ne
  exact (ne (hy.trans hx.symm)).elim

theorem Regular.sum (a : Regular F) (b : Regular G) : Regular (Layer.sum F G) where
  mono _ _ l := Set.union_subset_union (Set.image_mono (a.mono l)) (Set.image_mono (b.mono l))
  lift D := by
    rintro _ (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩)
    · obtain ⟨m,p,y,n⟩ := a.lift D hu
      refine ⟨Or.inl ⟨u,m,rfl⟩,Trees.casesOf p BOT,(Trees.cases_leaf ..).trans y,?_⟩
      rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) ne
      · rw [Trees.cases_leaf]
        exact n x hx fun l => ne (app_mono le_rfl l)
      rw [DataPrograms.cases_right,bot_apply]
    obtain ⟨m,p,y,n⟩ := b.lift D hv
    refine ⟨Or.inr ⟨v,m,rfl⟩,Trees.casesOf BOT p,(DataPrograms.cases_right ..).trans y,?_⟩
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) ne
    · rw [Trees.cases_leaf,bot_apply]
    rw [DataPrograms.cases_right]
    exact n x hx fun l => ne (app_mono le_rfl l)

theorem Regular.product (a : Regular F) (b : Regular G) : Regular (Layer.product F G) where
  mono _ _ l := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact ⟨u,a.mono l hu,v,b.mono l hv,rfl⟩
  lift D := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨m,p,y,n⟩ := a.lift D hu
    obtain ⟨m',q,y',n'⟩ := b.lift D hv
    refine ⟨⟨u,m,v,m',rfl⟩,app (app S (comp p hd)) (comp q tl),?_,?_⟩
    · rw [subs_apply,comp_apply,comp_apply,hd_pair,tl_pair,y,y',identity_apply]
    rintro _ ⟨x,hx,t,ht,rfl⟩ ne
    rw [subs_apply,comp_apply,comp_apply,hd_pair,tl_pair]
    by_cases l : x ≤ u
    · have w : ¬ t ≤ v := fun r => ne (app_mono (app_mono le_rfl l) r)
      rw [n' _ ht w]
      have h := app_mono (le_refl p) l
      rw [y] at h
      exact le_antisymm ((app_mono h (le_refl BOT)).trans_eq (identity_apply _)) (embed_bot_le _)
    rw [n _ hx l,bot_apply]

theorem Regular.compose (a : Regular F) (b : Regular G) : Regular (F ∘ G) :=
  ⟨a.mono.comp b.mono,fun D => (a.mono (b.lift D)).trans (a.lift _)⟩

end Hstar.Observation.Completion.Generation.Layer
