module

public import Hstar.Oracle.MembershipSyntax

/-! # Stable names in a growing finite context
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Henkin
variable {n m k : Nat}

theorem rename_comp (p : Formula n) (f : Fin n → Fin m) (g : Fin m → Fin k) :
    (p.rename f).rename g = p.rename (g ∘ f) := by
  have e {a b c : Nat} (f : Fin a → Fin b) (g : Fin b → Fin c) : lift g ∘ lift f = lift (g ∘ f) := by
    funext i
    cases i using Fin.cases <;> simp [lift]
  induction p generalizing m k with
  | eq | mem => rfl
  | neg _ ih | all _ ih | ex _ ih =>
    simp only [Formula.rename,ih,e]
  | and _ _ l r | or _ _ l r | imp _ _ l r | iff _ _ l r =>
    simp only [Formula.rename,l,r]

def pos (t i : Nat) : Fin (t + 1) := ⟨t-i,by omega⟩

def inst (t : Nat) (p : Formula n) (σ : Fin n → Nat) := p.rename (pos t ∘ σ)

def Ready (σ : Fin n → Nat) (t : Nat) := ∀ i, σ i ≤ t

theorem bound (σ : Fin n → Nat) : ∃ t, Ready σ t := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih fun i => σ i.succ
    refine ⟨max k (σ 0),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.le_max_right ..
    | succ i => exact Nat.le_trans (h i) (Nat.le_max_left ..)

theorem index_step {t i : Nat} (h : i ≤ t) : (pos t i).succ = pos (t + 1) i := by
  apply Fin.ext
  simp only [pos,Fin.val_succ]
  omega

theorem step {t : Nat} (p : Formula n) {σ : Fin n → Nat} (h : Ready σ t) :
    (inst t p σ).shift = inst (t + 1) p σ := by
  rw [Formula.shift,inst,inst,rename_comp]
  exact congrArg (fun f => p.rename f) (funext fun i => index_step (h i))

theorem fresh {t : Nat} (b : Formula (n + 1)) {σ : Fin n → Nat} (h : Ready σ t) :
    b.rename (lift (pos t ∘ σ)) = inst (t + 1) b (Fin.cases (t + 1) σ) := by
  apply congrArg (fun f => b.rename f)
  funext i
  cases i using Fin.cases with
  | zero => simp [lift,pos]
  | succ i => exact index_step (h i)

theorem plug (t : Nat) (b : Formula (n + 1)) (σ : Fin n → Nat) (i : Nat) :
    (b.rename (lift (pos t ∘ σ))).fill (pos t i) = inst t b (Fin.cases i σ) := by
  rw [Formula.fill,rename_comp]
  apply congrArg (fun f => b.rename f)
  funext j
  cases j using Fin.cases <;> simp [lift]

end Hstar.Membership.Henkin
