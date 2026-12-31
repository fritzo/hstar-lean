module

public import Hstar.Oracle.FiniteHeight
public import Hstar.Bohm.Strictness

/-! # Strict finite normal trees preserve bounded output height -/

@[expose] public section
namespace Hstar.Observation.Behavior
namespace Height
local notation "BOT" => (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local infixl:80 " ⋅ " => app
variable {x y : Behavior} {n : ℕ}

theorem body (fuel : ℕ) {m : ℕ} (b : Bohm m) (kill : Fin m → Bool)
    (h : b.headKilled fuel kill = true) (env : Fin m → Behavior)
    (k : ∀ i, kill i = true → Ends n (env i)) : Ends (n+fuel) (b.denote env) := by
  induction fuel generalizing m b with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact zero _
    | top => cases h
    | join a b =>
      rw [Bohm.denote_join]
      obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
      exact ((ih a kill i env k).join (ih b kill j env k)).more
    | lam b =>
      intro z
      rw [Bohm.denote_lam_apply]
      apply ih b (Fin.cases (motive := fun _ => Bool) false kill) h (Fin.cases (motive := fun _ => Behavior) z env)
      intro i
      exact Fin.cases (by intro e; cases e) (fun j l => k j l) i
    | kon b =>
      intro z
      rw [Bohm.denote_kon_apply]
      exact ih b kill h env k
    | head v args =>
      rw [Bohm.denote_head_values]
      exact ((k v h).args _).up (by omega)

theorem strict (fuel : ℕ) (b : Bohm 0) (h : b.strictHeads fuel = true) (k : Ends n x) :
    Ends (n+fuel) (b.denote Fin.elim0 ⋅ x) := by
  induction fuel generalizing b with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot,bot_apply]; exact zero _
    | top => cases h
    | join a b =>
      rw [Bohm.denote_join,sup_app]
      obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
      exact ((ih a i).join (ih b j)).more
    | lam b =>
      rw [Bohm.denote_lam_apply]
      apply Ends.more
      apply body fuel b (Fin.cases (motive := fun _ => Bool) true Fin.elim0) h
      exact fun i => Fin.cases (fun _ => k) (fun j => j.elim0) i
    | kon b =>
      rw [Bohm.denote_kon_apply]
      exact (body fuel b Fin.elim0 h _ (fun i => i.elim0)).more
    | head i => exact i.elim0

theorem no_piece (b : Bohm 0) (h : b.denote Fin.elim0 ⋅ BOT = BOT)
    (k : Ends n x) (l : b.denote Fin.elim0 ⋅ x ≤ I) : b.denote Fin.elim0 ⋅ x = BOT :=
  (strict b.weight b ((strictHeads_iff b).mpr h) k).trivial l

end Height
end Hstar.Observation.Behavior
