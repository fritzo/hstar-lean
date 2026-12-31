module

public import Hstar.KernelQuote.Extension
import Mathlib.Data.Fintype.Pi
import Hstar.KernelQuote.Convergence
import Hstar.Pair.JoinObstruction
public import Hstar.KernelQuote.HeadRules
import Hstar.KernelQuote.Literal

/-! # The exact finite selection criterion for new program operations -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

variable {α : Type} (p : α → Bits n)

/-- One representative for each answer that actually occurs. -/
theorem representatives : ∃ as : List α, ∀ a, ∃ b ∈ as, p b = p a := by
  classical
  let : Fintype (Set.range p) := Fintype.ofFinite _
  let pick : Set.range p → α := fun r => Classical.choose r.property
  refine ⟨Finset.univ.toList.map pick,fun a => ?_⟩
  let r : Set.range p := ⟨p a,a,rfl⟩
  exact ⟨pick r,List.mem_map.mpr ⟨r,by simp,rfl⟩,Classical.choose_spec r.property⟩

theorem implements (v : α → Term) :
    (∃ f : Term, ∀ a, val f ◇ val (code (p a)) = val (v a)) ↔ Preserves p v := by
  constructor
  · rintro ⟨f,e⟩ a b h
    rw [← e,← e]
    exact app_mono le_rfl ((order _ _).mpr h)
  intro h
  obtain ⟨as,k⟩ := representatives p
  exact ⟨emit p v as,fun a => emit_exact p v h as a (k a)⟩

theorem transport (q : α → Bits m) :
    (∃ f : Term, ∀ a, val f ◇ val (code (p a)) = val (code (q a))) ↔
      ∀ a b, Included (p a) (p b) → Included (q a) (q b) := by
  rw [implements p (fun x => code (q x))]
  simp only [Preserves,order,Included]

/-- A new positive Horn observation needs exactly monotonicity on attainable answers. -/
theorem additional {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (P : α → Prop) :
    (∃ f : Term, ∀ a, Proves s (.nle (f ▹ code (p a)) BOT) ↔ P a) ↔
      ∀ a b, Included (p a) (p b) → P a → P b := by
  classical
  constructor
  · rintro ⟨f,e⟩ a b h k
    rw [← e,Head.exact i j] at k ⊢
    exact fun u => k (le_bot_iff.mp ((app_mono (le_refl (val f))
      ((order _ _).mpr h)).trans u.le))
  intro h
  let v : α → Term := fun a => if P a then .identity else BOT
  have hv : Preserves p v := by
    intro a b e
    by_cases k : P a
    · simp [v,k,h a b e k]
    simp [v,k,denote_bottom]
  obtain ⟨f,e⟩ := (implements p v).mpr hv
  refine ⟨f,fun a => ?_⟩
  rw [Head.exact i j]
  change val f ◇ val (code (p a)) ≠ ⊥ ↔ _
  rw [e]
  by_cases k : P a <;> simp [v,k,identity_ne_bot,denote_bottom]

end Table

end Hstar.KernelQuote
