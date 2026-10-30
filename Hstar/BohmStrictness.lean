module

public import Hstar.BohmRename
public import Hstar.HeadExposure
public import Hstar.SemiCandidate

/-!
# The head-shape constraint on finite normal retractions

Strictness is decidable without inspecting head arguments: each surviving
head must be the distinguished first input. Joins require this of every
branch; new lambda binders cannot serve as strict heads. This isolates the
nonlinear argument reconstruction problem from the solved head condition.
-/

@[expose] public section

namespace Hstar

def Bohm.headKilled : Nat → {n : Nat} → (Fin n → Bool) → Bohm n → Bool
  | 0, _, _, _ => false
  | _fuel + 1, _, _, .bot => true
  | _fuel + 1, _, _, .top => false
  | fuel + 1, _, kill, .join a b => a.headKilled fuel kill && b.headKilled fuel kill
  | fuel + 1, _, kill, .lam b => b.headKilled fuel (Fin.cases false kill)
  | fuel + 1, _, kill, .kon b => b.headKilled fuel kill
  | _fuel + 1, _, kill, .head v _ => kill v

def Bohm.strictHeads : Nat → Bohm 0 → Bool
  | 0, _ => false
  | _fuel + 1, .bot => true
  | _fuel + 1, .top => false
  | fuel + 1, .join a b => a.strictHeads fuel && b.strictHeads fuel
  | fuel + 1, .lam b => b.headKilled fuel (Fin.cases true Fin.elim0)
  | fuel + 1, .kon b => b.headKilled fuel Fin.elim0
  | _fuel + 1, .head v _ => Fin.elim0 v

namespace Observation.Behavior

theorem applyList_bot (xs : List Behavior) : applyList ⊥ xs = ⊥ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [applyList, bot_apply, ih]

private def boolEnv {n : Nat} (kill : Fin n → Bool) (i : Fin n) : Behavior :=
  if kill i then ⊥ else ⊤

private theorem boolEnv_extend {n : Nat} (kill : Fin n → Bool) :
    boolEnv (Fin.cases false kill) = Fin.cases (⊤ : Behavior) (boolEnv kill) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem headKilled_sound (fuel : Nat) {n : Nat} (b : Bohm n) (kill : Fin n → Bool)
    (h : b.headKilled fuel kill = true) (env : Fin n → Behavior)
    (henv : ∀ i, kill i = true → env i = ⊥) : b.denote env = ⊥ := by
  induction fuel generalizing n b with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => exact Bohm.denote_bot env
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [Bohm.denote_join, ih a kill ha env henv, ih b kill hb env henv, sup_idem]
    | lam b =>
      change b.headKilled fuel (Fin.cases false kill) = true at h
      apply ext
      intro x
      rw [Bohm.denote_lam_apply, bot_apply]
      apply ih b (Fin.cases false kill) h (Fin.cases x env)
      intro i
      refine Fin.cases (by intro hi; cases hi) (fun j hj => henv j hj) i
    | kon b =>
      apply ext
      intro x
      rw [Bohm.denote_kon_apply, bot_apply]
      exact ih b kill h env henv
    | head v args =>
      rw [Bohm.denote_head_values, henv v h, applyList_bot]

private theorem headKilled_complete (fuel : Nat) {n : Nat} (b : Bohm n)
    (kill : Fin n → Bool) (hw : b.weight ≤ fuel)
    (h : b.denote (boolEnv kill) = ⊥) : b.headKilled fuel kill = true := by
  induction fuel generalizing n b with
  | zero => have hp := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => rfl
    | top =>
      rw [Bohm.denote_top] at h
      exact False.elim (bot_ne_top h.symm)
    | join a b =>
      rw [Bohm.denote_join] at h
      have ha : a.denote (boolEnv kill) = ⊥ :=
        (le_sup_left.trans_eq h).antisymm _root_.bot_le
      have hb : b.denote (boolEnv kill) = ⊥ :=
        (le_sup_right.trans_eq h).antisymm _root_.bot_le
      change a.weight + b.weight + 1 ≤ fuel + 1 at hw
      exact Bool.and_eq_true_iff.mpr ⟨ih a kill (by omega) ha, ih b kill (by omega) hb⟩
    | lam b =>
      have hh := congrArg (fun u : Behavior => app u ⊤) h
      rw [Bohm.denote_lam_apply, bot_apply, ← boolEnv_extend] at hh
      apply ih b (Fin.cases false kill) (by change b.weight + 1 ≤ fuel + 1 at hw; omega) hh
    | kon b =>
      have hh := congrArg (fun u : Behavior => app u ⊤) h
      rw [Bohm.denote_kon_apply, bot_apply] at hh
      apply ih b kill (by change b.weight + 1 ≤ fuel + 1 at hw; omega) hh
    | head v args =>
      change kill v = true
      cases hv : kill v with
      | true => rfl
      | false =>
        rw [Bohm.denote_head_values] at h
        have he : boolEnv kill v = ⊤ := by simp only [boolEnv, hv, Bool.false_eq_true, ite_false]
        rw [he, applyList_top] at h
        exact False.elim (bot_ne_top h.symm)

theorem strictHeads_sound (fuel : Nat) (b : Bohm 0) (h : b.strictHeads fuel = true) :
    app (b.denote Fin.elim0) ⊥ = ⊥ := by
  induction fuel generalizing b with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot, bot_apply]
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [Bohm.denote_join, sup_app, ih a ha, ih b hb, sup_idem]
    | lam b =>
      change b.headKilled fuel (Fin.cases true Fin.elim0) = true at h
      rw [Bohm.denote_lam_apply]
      apply headKilled_sound fuel b (Fin.cases true Fin.elim0) h (Fin.cases ⊥ Fin.elim0)
      intro i
      exact Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i
    | kon b =>
      rw [Bohm.denote_kon_apply]
      exact headKilled_sound fuel b Fin.elim0 h Fin.elim0 (fun i => Fin.elim0 i)
    | head v _ => exact Fin.elim0 v

theorem strictHeads_complete (fuel : Nat) (b : Bohm 0) (hw : b.weight ≤ fuel)
    (h : app (b.denote Fin.elim0) ⊥ = ⊥) : b.strictHeads fuel = true := by
  induction fuel generalizing b with
  | zero => have hp := b.weight_pos; omega
  | succ fuel ih =>
    cases b with
    | bot => rfl
    | top =>
      rw [Bohm.denote_top, top_apply] at h
      exact False.elim (bot_ne_top h.symm)
    | join a b =>
      rw [Bohm.denote_join, sup_app] at h
      have ha : app (a.denote Fin.elim0) ⊥ = ⊥ :=
        (le_sup_left.trans_eq h).antisymm _root_.bot_le
      have hb : app (b.denote Fin.elim0) ⊥ = ⊥ :=
        (le_sup_right.trans_eq h).antisymm _root_.bot_le
      change a.weight + b.weight + 1 ≤ fuel + 1 at hw
      exact Bool.and_eq_true_iff.mpr ⟨ih a (by omega) ha, ih b (by omega) hb⟩
    | lam b =>
      rw [Bohm.denote_lam_apply] at h
      apply headKilled_complete fuel b (Fin.cases true Fin.elim0)
        (by change b.weight + 1 ≤ fuel + 1 at hw; omega)
      have he : boolEnv (Fin.cases true Fin.elim0) =
          (Fin.cases (⊥ : Behavior) Fin.elim0 : Fin 1 → Behavior) := by
        funext i
        exact Fin.cases rfl (fun j => Fin.elim0 j) i
      rwa [he]
    | kon b =>
      rw [Bohm.denote_kon_apply] at h
      apply headKilled_complete fuel b Fin.elim0
        (by change b.weight + 1 ≤ fuel + 1 at hw; omega)
      have he : boolEnv (n := 0) Fin.elim0 = (Fin.elim0 : Fin 0 → Behavior) :=
        funext (fun i => Fin.elim0 i)
      rwa [he]
    | head v _ => exact Fin.elim0 v

theorem strictHeads_iff (b : Bohm 0) : b.strictHeads b.weight = true ↔
    app (b.denote Fin.elim0) ⊥ = ⊥ :=
  ⟨strictHeads_sound b.weight b, strictHeads_complete b.weight b le_rfl⟩

theorem admissible_strictHeads (rb : Bohm 0) {s : Behavior}
    (h : Algebra.Admissible (rb.denote Fin.elim0) s) : rb.strictHeads rb.weight = true :=
  (strictHeads_iff rb).mpr (admissible_strict h)

private theorem headKilled_inter (fuel : Nat) {n : Nat} (b : Bohm n)
    (k l : Fin n → Bool) : b.headKilled fuel (fun i => k i && l i) =
      (b.headKilled fuel k && b.headKilled fuel l) := by
  induction fuel generalizing n b with
  | zero => rfl
  | succ fuel ih =>
    cases b with
    | bot => rfl
    | top => rfl
    | head => rfl
    | kon b => exact ih b k l
    | join a b =>
      simp only [Bohm.headKilled, ih]
      cases a.headKilled fuel k <;> cases a.headKilled fuel l <;>
        cases b.headKilled fuel k <;> cases b.headKilled fuel l <;> rfl
    | lam b =>
      have hh := ih b (Fin.cases false k) (Fin.cases false l)
      have he : (fun i : Fin (n + 1) => Fin.cases false k i && Fin.cases false l i) =
          Fin.cases false (fun i => k i && l i) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [he] at hh
      exact hh

/-- A finite normal term uniformly below two distinct variables must be BOT.
This is the shared-argument constraint used to merge incompatible head spines. -/
theorem bohm_le_distinct_variables_bot {n : Nat} (b : Bohm n) (i j : Fin n)
    (hne : i ≠ j)
    (hi : ∀ env : Fin n → Behavior, b.denote env ≤ env i)
    (hj : ∀ env : Fin n → Behavior, b.denote env ≤ env j)
    (env : Fin n → Behavior) : b.denote env = ⊥ := by
  let ki : Fin n → Bool := fun v => decide (v = i)
  let kj : Fin n → Bool := fun v => decide (v = j)
  have hbi : b.denote (boolEnv ki) = ⊥ := by
    have he : boolEnv ki i = ⊥ := by simp only [boolEnv, ki, decide_true, ite_true]
    exact ((hi _).trans_eq he).antisymm _root_.bot_le
  have hbj : b.denote (boolEnv kj) = ⊥ := by
    have he : boolEnv kj j = ⊥ := by simp only [boolEnv, kj, decide_true, ite_true]
    exact ((hj _).trans_eq he).antisymm _root_.bot_le
  have hki := headKilled_complete b.weight b ki le_rfl hbi
  have hkj := headKilled_complete b.weight b kj le_rfl hbj
  have he : (fun v => ki v && kj v) = (fun _ : Fin n => false) := by
    funext v
    cases hv : ki v && kj v with
    | false => rfl
    | true =>
      obtain ⟨hvi, hvj⟩ := Bool.and_eq_true_iff.mp hv
      have hei : v = i := of_decide_eq_true hvi
      have hej : v = j := of_decide_eq_true hvj
      exact False.elim (hne (hei.symm.trans hej))
  have hh : b.headKilled b.weight (fun v => ki v && kj v) = true := by
    rw [headKilled_inter, hki, hkj]
    rfl
  rw [he] at hh
  exact headKilled_sound b.weight b (fun _ => false) hh env (by intro v hv; cases hv)

end Observation.Behavior
end Hstar
