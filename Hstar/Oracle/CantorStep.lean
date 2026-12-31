module

public import Hstar.Oracle.CantorQueries
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Universal success on binary streams reduces to the two residual programs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery.Cantor
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local notation "P" => Term.pair
local notation "BOT" => embed (⊥ : Behavior)

open Streams (initial)
def advance (b : Bool) : Term := P ▹ letter b
def rest (f : Completion) (b : Bool) := f ○ value (advance b)

theorem at_step (f : Completion) (s : ℕ → Bool) (n : ℕ) :
    f •ₐ approx s (n+1) = rest f (s 0) •ₐ approx (s ∘ Nat.succ) n := by
  rw [rest,comp_apply,advance,value_app,approx,approx,initial,value,value,letter_at,app_embed,app_embed]
  have e : Algebra.denote P = Cuts.push := by
    apply Algebra.ext
    intro a
    apply Algebra.ext
    intro b
    apply Algebra.ext
    intro i
    exact (Algebra.pair_apply a b i).trans (Cuts.push_apply ..).symm
  rw [e]

def enough (f : Completion) (n : ℕ) := ∀ s, f •ₐ approx s n ≠ BOT

theorem later {f : Completion} {n m : ℕ} (h : enough f n) (i : n ≤ m) : enough f m :=
  fun s e => h s (le_antisymm ((app_mono le_rfl (grows s i)).trans_eq e) (embed_bot_le _))

theorem zero (f : Completion) : enough f 0 ↔ f •ₐ BOT ≠ BOT :=
  ⟨fun h => h (fun _ => false),fun h _ => h⟩

theorem next (f : Completion) (n : ℕ) :
    enough f (n+1) ↔ ∀ b, enough (rest f b) n := by
  constructor
  · intro h b s
    let t : ℕ → Bool := fun i => Nat.casesOn i b s
    have v := h t
    rw [at_step] at v
    exact v
  intro h s
  rw [at_step]
  exact h _ _

theorem halves (f : Completion) :
    live f ↔ live (rest f false) ∧ live (rest f true) := by
  simp only [live,finite_depth]
  constructor
  · rintro ⟨n,h⟩
    have k := (next f n).mp (later h (Nat.le_succ n))
    exact ⟨⟨n,k false⟩,⟨n,k true⟩⟩
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩
  refine ⟨max i j + 1,(next _ _).mpr ?_⟩
  intro t
  cases t
  · exact later a (le_max_left ..)
  exact later b (le_max_right ..)

end Hstar.Observation.Completion.Discovery.Cantor
