module

public import Hstar.Oracle.VectorRepeat
import Hstar.Oracle.CompletedOrder

/-! # One finite program recovers the sequence from every realizer -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "B" => Term.b
local notation "S" => Term.s
local notation "L" => (Term.app Term.c Term.b)

open StreamOrder (bit)

def project := (L ▹ (cons ▹ I)) ◆ (B ▹ head) ◆ (C ▹ S ▹ (eval K ◆ fill))

theorem project_at (f z : Completion) : value project •ₐ f •ₐ z =
    value head •ₐ (f •ₐ put (value I) z •ₐ (value fill •ₐ put (value I) z •ₐ value K)) := by
  simp only [project,value_comp,value_app,comp_apply,vc,vb,vs,eval_at,put]

def probe (n : ℕ) : Vector Bool (n+1) := Vector.replicate _ true

theorem project_size (f : Completion) (n : ℕ) : value project •ₐ f •ₐ size n =
    value head •ₐ (f •ₐ size (n+1) •ₐ name bit (probe n)) := by
  rw [project_at,← size_succ,fill_at,name,probe,Vector.toList_replicate,List.map_replicate]
  rfl

def samples (F : Arrow Bool Bool) (n : ℕ) :=
  ((F (n+1) (probe n)).toList.head? : Option Bool).getD false

theorem reads {f : Completion} {F : Arrow Bool Bool} (h : Runs bit bit f F) :
    Spells (samples F) (value project •ₐ f) := by
  intro n
  rw [project_size,h,name,samples]
  have k : (F (n+1) (probe n)).toList.length = n+1 := Vector.length_toList
  cases e : (F (n+1) (probe n)).toList with
  | nil => simp_all
  | cons a l =>
    rw [List.map_cons,encode,head_at]
    rfl

theorem recover {f : Completion} {s : ℕ → Bool} (k : Runs bit bit f (repeats s)) :
    Spells s (value project •ₐ f) := by
  intro n
  rw [project_size,k,repeats_at,List.replicate_succ,encode,head_at,Nat.succ_sub_one]

theorem relative (D : Set Completion)
    (closed : ∀ t : Term, ∀ x ∈ D, value t •ₐ x ∈ D) (s : ℕ → Bool) :
    (∃ f ∈ D, Runs bit bit f (repeats s)) ↔ (∃ u ∈ D, Spells s u) := by
  constructor
  · rintro ⟨f,j,k⟩
    exact ⟨_,closed project _ j,recover k⟩
  rintro ⟨u,j,k⟩
  exact ⟨_,closed inflate _ j,promote k⟩

end Hstar.Observation.Completion.ScottData.LeanVec
