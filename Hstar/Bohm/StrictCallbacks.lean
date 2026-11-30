module

public import Hstar.Bohm.Robustness
public import Hstar.Bohm.Strictness

/-! The robust-argument decision theorem under semantic strictness and a
single hole occurrence per path. Positions in Lean are numbered from zero. -/

@[expose] public section

namespace Hstar

open Observation (Behavior)

mutual

/-- No path contains the hole at two distinct head nodes. -/
def Bohm.holeLinear {n : Nat} (hole : Fin n) : Bohm n → Bool
  | .bot | .top => true
  | .join a b => a.holeLinear hole && b.holeLinear hole
  | .lam b => b.holeLinear hole.succ
  | .kon b => b.holeLinear hole
  | .head v args => if v = hole then args.avoids hole else args.holeLinear hole

def BohmArgs.holeLinear {n : Nat} (hole : Fin n) : BohmArgs n → Bool
  | .nil => true
  | .cons b bs => b.holeLinear hole && bs.holeLinear hole

end

private theorem holeMask_lift {n : Nat} (hole : Fin n) :
    Fin.cases false (fun j => decide (j = hole)) =
      (fun j : Fin (n + 1) => decide (j = hole.succ)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hn : (0 : Fin (n + 1)) ≠ hole.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at hv
      omega
    simp [hn]
  · simp

theorem Bohm.callback_of_headKilled (fuel : Nat) {n : Nat} (c : Bohm n) (hole : Fin n)
    (hk : c.headKilled fuel (fun j => decide (j = hole)) = true)
    (hl : c.holeLinear hole = true) : c.callback hole = true := by
  induction fuel generalizing n c with
  | zero => cases hk
  | succ fuel ih =>
    cases c with
    | bot => rfl
    | top => cases hk
    | join a b =>
      obtain ⟨hka, hkb⟩ := Bool.and_eq_true_iff.mp hk
      obtain ⟨hla, hlb⟩ := Bool.and_eq_true_iff.mp hl
      exact Bool.and_eq_true_iff.mpr ⟨ih a hole hka hla, ih b hole hkb hlb⟩
    | lam b =>
      change b.headKilled fuel (Fin.cases false (fun j => decide (j = hole))) = true at hk
      rw [holeMask_lift] at hk
      exact ih b hole.succ hk hl
    | kon b => exact ih b hole hk hl
    | head v args =>
      have hv : v = hole := of_decide_eq_true hk
      simpa only [Bohm.callback, hv, decide_true, Bool.true_and] using
        (show args.avoids hole = true from by simpa only [Bohm.holeLinear, hv, ite_true] using hl)

theorem Bohm.callback_of_strict (c : Bohm 1) (hs : c.fill ⊥ = ⊥)
    (hl : c.holeLinear 0 = true) : c.callback 0 = true := by
  have hstrict : Observation.Behavior.app ((Bohm.lam c).denote Fin.elim0) ⊥ = ⊥ := by
    simpa only [Bohm.denote_lam_apply, Bohm.fill] using hs
  have hk := (Observation.Behavior.strictHeads_iff (.lam c)).mpr hstrict
  change c.headKilled c.weight (Fin.cases true Fin.elim0) = true at hk
  have hm : Fin.cases true Fin.elim0 = (fun j : Fin 1 => decide (j = 0)) := by
    funext j
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    rfl
  rw [hm] at hk
  exact c.callback_of_headKilled c.weight 0 hk hl

theorem Bohm.robustArgs_iff_of_strict (c : Bohm 1) (ht : c.topFree = true)
    (hl : c.holeLinear 0 = true) (hs : c.fill ⊥ = ⊥) :
    c.robustArgs = true ↔ c.Robust :=
  c.robustArgs_iff (c.callback_of_strict hs hl) ht

/-- Robustness against the finite TOP-free witness class already implies
robustness against every concrete observation behavior. -/
theorem Bohm.robustArgs_iff_finite (c : Bohm 1) (ht : c.topFree = true)
    (hl : c.holeLinear 0 = true) (hs : c.fill ⊥ = ⊥) :
    c.robustArgs = true ↔
      ∀ w : Bohm 0, w.topFree = true → w.denote Fin.elim0 ≠ ⊥ →
        c.fill (w.denote Fin.elim0) ≠ ⊥ := by
  have hc := c.callback_of_strict hs hl
  constructor
  · intro h w _ hw
    exact c.robustArgs_sound hc h _ hw
  · intro h
    cases hg : c.robustArgs with
    | true => rfl
    | false =>
      obtain ⟨position, _, ht, hw, hf⟩ := c.robustArgs_counterexample hc ht hg
      exact False.elim (h _ ht hw hf)

/-- Bind every variable except the outermost one, which remains the hole. -/
def Bohm.closeContext : (n : Nat) → Bohm (n + 1) → Bohm 1
  | 0, b => b
  | n + 1, b => (Bohm.lam b).closeContext n

theorem Bohm.callback_closeContext (n : Nat) (b : Bohm (n + 1)) :
    (b.closeContext n).callback 0 = b.callback (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.lam b)

theorem Bohm.goodAt_closeContext (n : Nat) (b : Bohm (n + 1)) (position : Nat) :
    (b.closeContext n).goodAt 0 position = b.goodAt (Fin.last n) position := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.lam b)

theorem Bohm.topFree_closeContext (n : Nat) (b : Bohm (n + 1)) :
    (b.closeContext n).topFree = b.topFree := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.lam b)

def Bohm.singleBranch {n : Nat} (args : BohmArgs (n + 1)) : Bohm 1 :=
  (Bohm.head (Fin.last n) args).closeContext n

private theorem all_rigid_iff_positions {n : Nat} (xs : List (Bohm n)) :
    xs.all (fun a => a.hasRigid (fun _ => true)) = true ↔
      ∀ position : Nat, (match xs[position]? with
        | none => true
        | some a => a.hasRigid (fun _ => true)) = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    constructor
    · intro h position
      obtain ⟨ha, hxs⟩ := Bool.and_eq_true_iff.mp h
      cases position with
      | zero => exact ha
      | succ position => exact ih.mp hxs position
    · intro h
      exact Bool.and_eq_true_iff.mpr ⟨h 0, ih.mpr (fun position => h (position + 1))⟩

/-- The single-branch corollary, with all external variables bound outside
the arguments and the distinguished outermost variable left as the hole. -/
theorem Bohm.singleBranch_robust_iff {n : Nat} (args : BohmArgs (n + 1))
    (ha : args.avoids (Fin.last n) = true) (ht : args.topFree = true) :
    (Bohm.singleBranch args).Robust ↔ args.elems.all (fun a => a.hasRigid (fun _ => true)) = true := by
  have hc : (Bohm.singleBranch args).callback 0 = true := by
    simpa only [Bohm.singleBranch, Bohm.callback_closeContext, Bohm.callback,
      decide_true, Bool.true_and] using ha
  have ht' : (Bohm.singleBranch args).topFree = true := by
    simpa only [Bohm.singleBranch, Bohm.topFree_closeContext, Bohm.topFree] using ht
  rw [← (Bohm.singleBranch args).robustArgs_iff hc ht', (Bohm.singleBranch args).robustArgs_iff_goodAt]
  simp only [Bohm.singleBranch, Bohm.goodAt_closeContext, Bohm.goodAt,
    decide_true, Bool.true_and]
  exact (all_rigid_iff_positions args.elems).symm

end Hstar
