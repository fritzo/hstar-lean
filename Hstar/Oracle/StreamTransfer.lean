module

public import Hstar.Oracle.StreamSearchLimit
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.ProjectiveStreams
import Hstar.Oracle.WitnessSearch
import Hstar.Oracle.StreamDiagonal
import Hstar.Oracle.TraceTest
import Hstar.Oracle.CompletedOrder

/-! # Universal success on any collection that can read every natural number stream -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "BOT" => embed (⊥ : Behavior)

open StreamOrder
open PartrecCompiler (num)
local notation "N" => (fun i => embed (num i))

def Over (X : Set Completion) (R : Completion → Prop) (f : Completion) :=
  ∀ x ∈ X, R (f •ₐ x)

/-- The readers may be unrelated programs and names need not be unique. -/
structure Readings (X : Set Completion) (d : ℕ → Completion) : Prop where
  total : ∀ x ∈ X, ∃ t : ℕ → ℕ, ∀ i, d i •ₐ x = embed (num (t i))
  onto : ∀ t : ℕ → ℕ, ∃ x ∈ X, ∀ i, d i •ₐ x = embed (num (t i))

variable {X : Set Completion} {d : ℕ → Completion} {R : Completion → Prop}

theorem transfer (h : Readings X d) (a : R I) (b : ¬ R BOT) : ¬ Positive (Over X R) := by
  obtain ⟨U,good,bad⟩ := diagonal
  rw [MeasureTheory.AnalyticSet] at good
  rcases good with e|⟨F,c,e⟩
  · have u : U = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra i
      exact Set.notMem_empty x (e ▸ (show x ∈ Uᶜ from i))
    rw [u] at bad
    exact (bad (by simpa only [Set.image_id] using
      (isOpen_univ (X := ℕ → ℕ)).analyticSet_image continuous_id)).elim
  let V : Set (ℕ → ℕ × ℕ) := {z | (fun i => (z i).1) ≠ F (fun i => (z i).2)}
  have o : IsOpen V := isOpen_ne_fun
    (continuous_pi fun i => continuous_fst.comp (continuous_apply i))
    (c.comp (continuous_pi fun i => continuous_snd.comp (continuous_apply i)))
  obtain ⟨w,k⟩ := select_open num_separated.withNat o
  let q := Horn.curryConsumer •ₐ (w ○ zipProgram)
  intro m
  obtain ⟨Q,j,z⟩ := m.pre ((C •ₐ B •ₐ Kernel.pack d) ○ q)
  apply bad
  apply project j
  intro s x hx
  rw [← z]
  constructor
  · intro u y l
    obtain ⟨t,r⟩ := h.total y l
    have n : Names N t (Kernel.pack d •ₐ y) := fun i => (Kernel.pack_at ..).trans (r i)
    have v : (fun i => (s i,t i)) ∈ V := by
      change s ≠ F t
      intro eq
      exact (show s ∈ Uᶜ by rw [← e]; exact ⟨t,eq.symm⟩) u
    unfold q
    rwa [comp_apply,tran_apply,TraceTest.blue,Horn.curry_at,comp_apply,(k _ _ (zip_at hx n)).1 v]
  intro y
  by_contra no
  have l : s ∈ Uᶜ := no
  rw [← e] at l
  obtain ⟨t,rfl⟩ := l
  obtain ⟨u,m,r⟩ := h.onto t
  have n : Names N t (Kernel.pack d •ₐ u) := fun i => (Kernel.pack_at ..).trans (r i)
  have v : (fun i => (F t i,t i)) ∉ V := fun ne => ne rfl
  have step := y u m
  unfold q at step
  rw [comp_apply,tran_apply,TraceTest.blue,Horn.curry_at,comp_apply,(k _ _ (zip_at hx n)).2 v] at step
  exact b step

end Hstar.Observation.Completion.Discovery
