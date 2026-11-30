module

public import Hstar.Bohm.Rename
import Mathlib.Data.Nat.Basic

/-! Normal substitution of variables or TOP, including erasure of a root binder. -/

@[expose] public section

namespace Hstar

def liftTopRen {n m : Nat} (ρ : Fin n → Option (Fin m)) : Fin (n + 1) → Option (Fin (m + 1)) :=
  Fin.cases (some 0) (fun i => (ρ i).map Fin.succ)

def topRenEnv {n m : Nat} (ρ : Fin n → Option (Fin m))
    (env : Fin m → Observation.Behavior) (i : Fin n) : Observation.Behavior :=
  match ρ i with
  | none => ⊤
  | some j => env j

mutual

def Bohm.mapTop {n m : Nat} (ρ : Fin n → Option (Fin m)) : Bohm n → Bohm m
  | .bot => .bot
  | .top => .top
  | .join a b => .join (a.mapTop ρ) (b.mapTop ρ)
  | .lam b => .lam (b.mapTop (liftTopRen ρ))
  | .kon b => .kon (b.mapTop ρ)
  | .head v bs => match ρ v with
    | none => .top
    | some w => .head w (bs.mapTop ρ)

def BohmArgs.mapTop {n m : Nat} (ρ : Fin n → Option (Fin m)) : BohmArgs n → BohmArgs m
  | .nil => .nil
  | .cons b bs => .cons (b.mapTop ρ) (bs.mapTop ρ)

end

mutual

theorem Bohm.denote_mapTop {n m : Nat} (b : Bohm n) (ρ : Fin n → Option (Fin m))
    (env : Fin m → Observation.Behavior) :
    (b.mapTop ρ).denote env = b.denote (topRenEnv ρ env) := by
  cases b with
  | bot => rw [Bohm.mapTop, Bohm.denote_bot, Bohm.denote_bot]
  | top => rw [Bohm.mapTop, Bohm.denote_top, Bohm.denote_top]
  | join a b =>
    rw [Bohm.mapTop, Bohm.denote_join, Bohm.denote_join, Bohm.denote_mapTop, Bohm.denote_mapTop]
  | kon b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.mapTop, Bohm.denote_kon_apply, Bohm.denote_kon_apply, Bohm.denote_mapTop]
  | lam b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.mapTop, Bohm.denote_lam_apply, Bohm.denote_lam_apply, Bohm.denote_mapTop]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    cases hj : ρ j <;> simp only [topRenEnv, liftTopRen, Fin.cases_succ, hj, Option.map]
  | head v bs =>
    cases hv : ρ v with
    | none =>
      simp only [Bohm.mapTop, hv, Bohm.denote_top]
      rw [Bohm.denote_head_values]
      simp only [topRenEnv, hv]
      rw [Observation.Behavior.applyList_top]
    | some w =>
      simp only [Bohm.mapTop, hv]
      rw [Bohm.denote_head_values, Bohm.denote_head_values, BohmArgs.values_mapTop]
      simp only [topRenEnv, hv]

theorem BohmArgs.values_mapTop {n m : Nat} (bs : BohmArgs n)
    (ρ : Fin n → Option (Fin m)) (env : Fin m → Observation.Behavior) :
    (bs.mapTop ρ).values env = bs.values (topRenEnv ρ env) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    change (b.mapTop ρ).denote env :: (bs.mapTop ρ).values env = _
    rw [Bohm.denote_mapTop, BohmArgs.values_mapTop]
    rfl

end

mutual

theorem Bohm.mapTop_weight {n m : Nat} (b : Bohm n) (ρ : Fin n → Option (Fin m)) :
    (b.mapTop ρ).weight ≤ b.weight := by
  cases b with
  | bot => exact le_rfl
  | top => exact le_rfl
  | join a b =>
    exact Nat.add_le_add_right (Nat.add_le_add (Bohm.mapTop_weight a ρ) (Bohm.mapTop_weight b ρ)) 1
  | kon b => exact Nat.add_le_add_right (Bohm.mapTop_weight b ρ) 1
  | lam b => exact Nat.add_le_add_right (Bohm.mapTop_weight b (liftTopRen ρ)) 1
  | head v bs =>
    cases hv : ρ v with
    | none => simp only [Bohm.mapTop, hv, Bohm.weight]; omega
    | some w =>
      simp only [Bohm.mapTop, hv, Bohm.weight]
      exact Nat.add_le_add_right (BohmArgs.mapTop_weight bs ρ) 1

theorem BohmArgs.mapTop_weight {n m : Nat} (bs : BohmArgs n) (ρ : Fin n → Option (Fin m)) :
    (bs.mapTop ρ).weight ≤ bs.weight := by
  cases bs with
  | nil => exact le_rfl
  | cons b bs =>
    exact Nat.add_le_add_right
      (Nat.add_le_add (Bohm.mapTop_weight b ρ) (BohmArgs.mapTop_weight bs ρ)) 1

end

def Bohm.substTop {n : Nat} (b : Bohm (n + 1)) : Bohm n := b.mapTop (Fin.cases none some)

theorem Bohm.denote_substTop {n : Nat} (b : Bohm (n + 1))
    (env : Fin n → Observation.Behavior) :
    b.substTop.denote env = b.denote (Fin.cases ⊤ env) := by
  rw [Bohm.substTop, Bohm.denote_mapTop]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem Bohm.substTop_weight {n : Nat} (b : Bohm (n + 1)) : b.substTop.weight ≤ b.weight :=
  b.mapTop_weight _

end Hstar
