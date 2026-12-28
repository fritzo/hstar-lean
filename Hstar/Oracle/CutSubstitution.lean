module

public import Hstar.Oracle.CutTerms

/-! # Capture-free substitution under a zero cut -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Raw

def liftSub (σ : ℕ → Raw) : ℕ → Raw
  | 0 => var 0
  | n+1 => (σ n).shift

def sub (σ : ℕ → Raw) : Raw → Raw
  | .var n => σ n
  | .lit a => lit a
  | .ap a b => ap (a.sub σ) (b.sub σ)
  | .bind p => bind (p.sub (liftSub σ))

def plug (a : Raw) : ℕ → Raw
  | 0 => a
  | n+1 => var n

def inst (p a : Raw) := p.sub (plug a)

theorem run_sub (p : Raw) (σ : ℕ → Raw) (ρ : Store) :
    run ρ (p.sub σ) = run (fun i => run ρ (σ i)) p := by
  have he (x : Completion) (τ : ℕ → Raw) (η : Store) :
      (fun i => run (cons x η) (liftSub τ i)) = cons x (fun i => run η (τ i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ n => exact run_shift _ _ _
  induction p generalizing σ ρ <;> simp only [sub,run, *]

theorem run_inst (p a : Raw) (ρ : Store) :
    run ρ (p.inst a) = run (cons (run ρ a) ρ) p := by
  rw [inst, run_sub]
  congr 1
  funext i
  cases i <;> rfl

theorem ren_ren (p : Raw) (r s : ℕ → ℕ) : (p.ren r).ren s = p.ren (s ∘ r) := by
  have hu (r s : ℕ → ℕ) : up s ∘ up r = up (s ∘ r) := by
    funext i; cases i <;> rfl
  induction p generalizing r s <;> simp only [ren, *]; rfl

theorem sub_ren (p : Raw) (r : ℕ → ℕ) (σ : ℕ → Raw) :
    (p.ren r).sub σ = p.sub (σ ∘ r) := by
  have hu (r : ℕ → ℕ) (σ : ℕ → Raw) : liftSub σ ∘ up r = liftSub (σ ∘ r) := by
    funext i; cases i <;> rfl
  induction p generalizing r σ <;> simp only [ren,sub, *]; rfl

theorem ren_sub (p : Raw) (σ : ℕ → Raw) (r : ℕ → ℕ) :
    (p.sub σ).ren r = p.sub (fun i => (σ i).ren r) := by
  have hu (r : ℕ → ℕ) (σ : ℕ → Raw) :
      (fun i => (liftSub σ i).ren (up r)) = liftSub (fun i => (σ i).ren r) := by
    funext i
    cases i with
    | zero => rfl
    | succ n => simp only [liftSub, shift, ren_ren]; rfl
  induction p generalizing r σ <;> simp only [ren,sub, *]

theorem sub_id (p : Raw) : p.sub var = p := by
  have he : liftSub var = var := by funext i; cases i <;> rfl
  induction p <;> simp only [sub, *]

theorem ren_as_sub (p : Raw) (r : ℕ → ℕ) : p.ren r = p.sub (var ∘ r) := by
  rw [← sub_ren, sub_id]

theorem sub_shift (p : Raw) (σ : ℕ → Raw) :
    p.shift.sub (liftSub σ) = (p.sub σ).shift := by
  rw [shift, shift, sub_ren, ren_sub]
  rfl

theorem sub_insert (p : Raw) (σ : ℕ → Raw) :
    (p.ren (up Nat.succ)).sub (liftSub (liftSub σ)) =
      (p.sub (liftSub σ)).ren (up Nat.succ) := by
  rw [sub_ren, ren_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [Function.comp_apply, up, liftSub, shift, ren_ren]; rfl

-- Substitution commutes with each derived operation, including comprehension.
theorem sub_neg (p : Raw) (σ : ℕ → Raw) : p.neg.sub σ = (p.sub σ).neg := by
  rw [neg, sub, sub_shift]; rfl

theorem sub_both (p q : Raw) (σ : ℕ → Raw) :
    (p.both q).sub σ = (p.sub σ).both (q.sub σ) := rfl

theorem sub_imp (p q : Raw) (σ : ℕ → Raw) :
    (p.imp q).sub σ = (p.sub σ).imp (q.sub σ) := by
  simp only [imp, sub_neg, sub_both]

theorem sub_ann (p : Raw) (σ : ℕ → Raw) : p.ann.sub σ = (p.sub σ).ann := by
  simp only [ann, sub, sub_shift, liftSub]

theorem sub_eq (p q : Raw) (σ : ℕ → Raw) :
    (p.eq q).sub σ = (p.sub σ).eq (q.sub σ) := by
  simp only [eq, sub_both, le, sub, sub_ann]

theorem sub_num (p : Raw) (σ : ℕ → Raw) : p.num.sub σ = (p.sub σ).num := by
  simp only [num, sub_both, sub_eq, sub]

theorem sub_all (p : Raw) (σ : ℕ → Raw) :
    p.all.sub σ = (p.sub (liftSub σ)).all := by simp only [all, sub, sub_neg]

theorem sub_allNat (p : Raw) (σ : ℕ → Raw) :
    p.allNat.sub σ = (p.sub (liftSub σ)).allNat := by
  simp only [allNat, sub_all, sub_imp, sub_num, sub, liftSub]

theorem sub_collect (p : Raw) (σ : ℕ → Raw) :
    p.collect.sub σ = (p.sub (liftSub σ)).collect := by
  simp only [collect, sub, sub_allNat, sub_imp, sub_insert, liftSub]; rfl

end Hstar.Observation.Completion.Cut.Raw
