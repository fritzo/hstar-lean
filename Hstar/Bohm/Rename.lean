module

public import Hstar.Bohm
public import Hstar.Head.Exposure
import Hstar.NormalReadback

/-! Scope-preserving renaming and a structural weight for finite normal trees. -/

@[expose] public section

namespace Hstar

mutual

def Bohm.rename {n m : Nat} (ρ : Fin n → Fin m) : Bohm n → Bohm m
  | .bot => .bot
  | .top => .top
  | .join a b => .join (a.rename ρ) (b.rename ρ)
  | .lam b => .lam (b.rename (Fin.cases 0 (fun i => (ρ i).succ)))
  | .kon b => .kon (b.rename ρ)
  | .head v xs => .head (ρ v) (xs.rename ρ)

def BohmArgs.rename {n m : Nat} (ρ : Fin n → Fin m) : BohmArgs n → BohmArgs m
  | .nil => .nil
  | .cons b bs => .cons (b.rename ρ) (bs.rename ρ)

end

mutual

def Bohm.weight {n : Nat} : Bohm n → Nat
  | .bot | .top => 1
  | .join a b => a.weight + b.weight + 1
  | .lam b | .kon b => b.weight + 1
  | .head _ xs => xs.weight + 1

def BohmArgs.weight {n : Nat} : BohmArgs n → Nat
  | .nil => 0
  | .cons b bs => b.weight + bs.weight + 1

end

namespace BohmArgs

def elems {n : Nat} : BohmArgs n → List (Bohm n)
  | .nil => []
  | .cons b bs => b :: bs.elems

def values {n : Nat} (env : Fin n → Observation.Behavior) : BohmArgs n → List Observation.Behavior
  | .nil => []
  | .cons b bs => b.denote env :: bs.values env

theorem values_elems {n : Nat} (env : Fin n → Observation.Behavior) (xs : BohmArgs n) :
    xs.values env = xs.elems.map (Bohm.denote env) := by
  cases xs with
  | nil => rfl
  | cons b bs => exact congrArg (List.cons (b.denote env)) (values_elems env bs)

theorem values_toList {n : Nat} (env : Fin n → Observation.Behavior) (xs : BohmArgs n) :
    xs.toList.map (LambdaKappa.denote env) = xs.values env := by
  cases xs with
  | nil => rfl
  | cons b bs => exact congrArg (List.cons (b.denote env)) (values_toList env bs)

end BohmArgs

theorem Bohm.denote_head_values {n : Nat} (env : Fin n → Observation.Behavior)
    (v : Fin n) (xs : BohmArgs n) :
    (.head v xs : Bohm n).denote env = Observation.Behavior.applyList (env v) (xs.values env) := by
  change LambdaKappa.denote env (LambdaKappa.head v xs.toList) = _
  rw [LambdaKappa.head, LambdaKappa.denote_apps, BohmArgs.values_toList]
  rfl

mutual

theorem Bohm.denote_rename {n m : Nat} (b : Bohm n) (ρ : Fin n → Fin m)
    (env : Fin m → Observation.Behavior) :
    (b.rename ρ).denote env = b.denote (fun i => env (ρ i)) := by
  cases b with
  | bot => exact (Bohm.denote_bot _).trans (Bohm.denote_bot _).symm
  | top => exact (Bohm.denote_top _).trans (Bohm.denote_top _).symm
  | join a b =>
    rw [Bohm.rename, Bohm.denote_join, Bohm.denote_join,
      Bohm.denote_rename a, Bohm.denote_rename b]
  | lam b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.rename, Bohm.denote_lam_apply, Bohm.denote_lam_apply]
    change (b.rename (Fin.cases 0 (fun i => (ρ i).succ))).denote (Fin.cases x env) = _
    rw [Bohm.denote_rename]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | kon b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.rename, Bohm.denote_kon_apply, Bohm.denote_kon_apply]
    exact Bohm.denote_rename b ρ env
  | head v xs =>
    rw [Bohm.rename, Bohm.denote_head_values, Bohm.denote_head_values, BohmArgs.values_rename]

theorem BohmArgs.values_rename {n m : Nat} (xs : BohmArgs n) (ρ : Fin n → Fin m)
    (env : Fin m → Observation.Behavior) :
    (xs.rename ρ).values env = xs.values (fun i => env (ρ i)) := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    change (b.rename ρ).denote env :: (bs.rename ρ).values env = _
    rw [Bohm.denote_rename, BohmArgs.values_rename]
    rfl

end

mutual

theorem Bohm.weight_rename {n m : Nat} (b : Bohm n) (ρ : Fin n → Fin m) :
    (b.rename ρ).weight = b.weight := by
  cases b with
  | bot | top => rfl
  | join a b =>
    simp only [Bohm.rename, Bohm.weight, Bohm.weight_rename a, Bohm.weight_rename b]
  | lam b => simp only [Bohm.rename, Bohm.weight, Bohm.weight_rename b]
  | kon b => simp only [Bohm.rename, Bohm.weight, Bohm.weight_rename b]
  | head v xs => simp only [Bohm.rename, Bohm.weight, BohmArgs.weight_rename xs]

theorem BohmArgs.weight_rename {n m : Nat} (xs : BohmArgs n) (ρ : Fin n → Fin m) :
    (xs.rename ρ).weight = xs.weight := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    simp only [BohmArgs.rename, BohmArgs.weight, Bohm.weight_rename b, BohmArgs.weight_rename bs]

end

theorem Bohm.weight_pos {n : Nat} (b : Bohm n) : 0 < b.weight := by
  cases b <;> simp only [Bohm.weight] <;> omega

theorem BohmArgs.length_le_weight {n : Nat} (bs : BohmArgs n) : bs.elems.length ≤ bs.weight :=
  match bs with
  | .nil => Nat.le_refl 0
  | .cons b bs => by
    have h := BohmArgs.length_le_weight bs
    change bs.elems.length + 1 ≤ b.weight + bs.weight + 1
    omega

theorem BohmArgs.weight_le_of_mem {n : Nat} (bs : BohmArgs n) (b : Bohm n)
    (h : b ∈ bs.elems) : b.weight ≤ bs.weight :=
  match bs with
  | .nil => by cases h
  | .cons a bs => by
    rcases List.mem_cons.mp h with h | h
    · subst b
      change a.weight ≤ a.weight + bs.weight + 1
      omega
    · have hb := BohmArgs.weight_le_of_mem bs b h
      change b.weight ≤ a.weight + bs.weight + 1
      omega

end Hstar
