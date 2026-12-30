module

public import Hstar.Oracle.WorkCancelProof
import Hstar.Oracle.FoldPairModel
public import Hstar.Oracle.WorkBoundary

/-! # The single closed nonzero test carries the failure of the square model
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
theorem of_mixed {s : Bundle} {l : List Mixed.Rule} (i : l.map raw ⊆ s) {f : Mixed.Fact}
    (d : Mixed.Derives l f) : Proves s (inject f) := by
  induction d with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h j => exact .trans h j
  | ap _ _ h j => exact .ap h j
  | convert _ _ h j => exact .yes h j
  | @fire c m σ _ h =>
    apply Proves.fire (c := raw c) (i (List.mem_map_of_mem m)) σ
    intro p l
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp l
    exact h a j


namespace Cancel
open Flat Square Power

def theory (b : Bool) := smaller b ++ supplement

theorem included (b : Bool) : smaller b ⊆ core b := by
  intro c h
  obtain ⟨k,i,rfl⟩ := List.mem_map.mp h
  apply List.mem_map_of_mem
  simp only [FoldPair.without,FoldPair.vanish,Leibniz.extend,List.map_append,
    List.mem_append,List.mem_cons] at *
  tauto

theorem model (b : Bool) : Certified (theory b) :=
  ((core_certified b).sub (included b)).append supplement_ok

theorem present (b : Bool) :
    (Leibniz.extend (extra ++ FoldPair.core b Annihilator.collectRule)).map raw ⊆ theory b := by
  intro c h
  obtain ⟨k,i,rfl⟩ := List.mem_map.mp h
  by_cases j : k ∈ FoldPair.without b
  · exact List.mem_append_left _ (List.mem_map_of_mem j)
  have a : k ∈ extra.map Mixed.plain := by
    simp only [FoldPair.without,Leibniz.extend,List.map_append,List.mem_append,List.mem_cons] at *
    tauto
  rcases List.mem_cons.mp a with rfl|a
  · exact List.mem_append_right _ (.head _)
  obtain rfl := List.mem_singleton.mp a
  exact List.mem_append_right _ (.tail _ (.head _))

theorem translate (b : Bool) {s : Bundle} (i : theory b ⊆ s) (m : Certified s)
    {Γ : Ctx} (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Proves s (target q)) ∧
    (Proves s (target q) → ∀ ρ : Env Γ, q.trueAt ρ) :=
  ⟨fun d => of_mixed (List.Subset.trans (present b) i)
    (FoldPair.include_proof (xs := extra ++ FoldPair.core b Annihilator.collectRule) (source b d)),
   fun d => (Annihilator.Feedback.exactly q).mp (d.sound m)⟩

def alone : Bundle := [ground ⟨[],cancel⟩]

theorem necessary (b : Bool) :
    Proves (theory b) (target Twin.sentence) ∧
    ¬ Proves (smaller b ++ (bridges ++ alone)) (target Twin.sentence) := by
  have p : Preserved alone := by
    intro k h σ
    obtain rfl := List.mem_singleton.mp h
    exact ⟨True.intro,cancel_agrees⟩
  exact ⟨(translate b (List.Subset.refl _) (model b) _).1 Twin.proof,
    (boundary b p (certified_cons (fun _ _ => cancel_true) nil)).2⟩

end Cancel

end Hstar.Observation.Completion.Reflection.Work
