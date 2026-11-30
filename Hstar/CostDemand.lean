module

public import Hstar.Head.Replay
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Basic

/-!
# Computational demands with a target cost bound

Unlike semantic finite demands, these require a target head computation
no longer than the source computation. Arguments are related at smaller
indices, retaining duplication and all other interactions.
-/

@[expose] public section

namespace Hstar.Observation

theorem Within.cost_pos {n : Nat} {t : Code} {args : List Code} (h : Within n t args) : 0 < n := by
  cases h <;> omega

def CostDemand : Nat → Code → Code → Prop
  | 0, _, _ => True
  | n + 1, t, u => CostDemand n t u ∧
      ∀ xs ys : List Code, List.Forall₂ (CostDemand n) xs ys → Within (n + 1) t xs →
        ∃ k, k ≤ n + 1 ∧ Within k u ys

namespace CostDemand

theorem down {n : Nat} {t u : Code} (h : CostDemand (n + 1) t u) : CostDemand n t u := h.1

theorem antitone {n m : Nat} {t u : Code} (h : CostDemand n t u) (hm : m ≤ n) : CostDemand m t u := by
  induction n with
  | zero => have he : m = 0 := Nat.eq_zero_of_le_zero hm; subst m; trivial
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he | hl
    · subst m; exact h
    · exact ih h.down (Nat.le_of_lt_succ hl)

theorem observe {n : Nat} {t u : Code} (h : CostDemand n t u)
    {xs ys : List Code} (hs : List.Forall₂ (CostDemand (n - 1)) xs ys) (hw : Within n t xs) :
    ∃ k, k ≤ n ∧ Within k u ys := by
  cases n with
  | zero => cases hw
  | succ n => exact h.2 xs ys hs hw

theorem observe_le {n m : Nat} {t u : Code} (h : CostDemand n t u) (hm : m ≤ n)
    {xs ys : List Code} (hs : List.Forall₂ (CostDemand (n - 1)) xs ys) (hw : Within m t xs) :
    ∃ k, k ≤ m ∧ Within k u ys :=
  (h.antitone hm).observe (hs.imp (fun _ _ hh => hh.antitone (Nat.sub_le_sub_right hm 1))) hw

theorem of_observe (n : Nat) (t u : Code)
    (h : ∀ m, m ≤ n → ∀ xs ys : List Code,
      List.Forall₂ (CostDemand (m - 1)) xs ys → Within m t xs →
        ∃ k, k ≤ m ∧ Within k u ys) : CostDemand n t u := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih (fun m hm => h m (hm.trans (Nat.le_succ n))), h (n + 1) le_rfl⟩

theorem top (n : Nat) (t : Code) : CostDemand n t .top := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, fun _ ys _ _ => ⟨1, by omega, .top ys⟩⟩

theorem list_top (n : Nat) (xs : List Code) :
    List.Forall₂ (CostDemand n) xs (List.replicate xs.length .top) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (top n x) ih

theorem app {n : Nat} {f g x y : Code} (hf : CostDemand n f g) (hx : CostDemand n x y) :
    CostDemand n (.app f x) (.app g y) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.down hx.down, ?_⟩
    intro xs ys hs hw
    cases hw with
    | app hw =>
      obtain ⟨k, hk, hh⟩ := hf.down.observe
        (.cons (hx.down.antitone (Nat.sub_le n 1)) (hs.imp (fun _ _ h => h.antitone (Nat.sub_le n 1)))) hw
      exact ⟨k + 1, by omega, .app hh⟩

/-- Every program preserves the cost relation on all supplied arguments. -/
theorem refl (n : Nat) (t : Code) : CostDemand n t t := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih t, ?_⟩
    intro xs ys hs hw
    have transfer {a b : Code} {as bs : List Code}
        (ha : CostDemand n a b) (hargs : List.Forall₂ (CostDemand n) as bs)
        (hh : Within n a as) : ∃ k, k ≤ n ∧ Within k b bs :=
      ha.observe (hargs.imp (fun _ _ h => h.antitone (Nat.sub_le n 1))) hh
    cases hw with
    | top => exact ⟨1, le_rfl, .top ys⟩
    | app hw =>
      obtain ⟨k, hk, hh⟩ := transfer (ih _) (.cons (ih _) hs) hw
      exact ⟨k + 1, by omega, .app hh⟩
    | k hw =>
      cases hs with
      | cons hx hs => cases hs with
        | cons _ hs =>
          obtain ⟨k, hk, hh⟩ := transfer hx hs hw
          exact ⟨k + 1, by omega, .k hh⟩
    | i hw =>
      cases hs with
      | cons hx hs =>
        obtain ⟨k, hk, hh⟩ := transfer hx hs hw
        exact ⟨k + 1, by omega, .i hh⟩
    | b hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hg hs => cases hs with
          | cons hx hs =>
            obtain ⟨k, hk, hh⟩ := transfer (hf.app (hg.app hx)) hs hw
            exact ⟨k + 1, by omega, .b hh⟩
    | w hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hx hs =>
          obtain ⟨k, hk, hh⟩ := transfer ((hf.app hx).app hx) hs hw
          exact ⟨k + 1, by omega, .w hh⟩
    | s hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hg hs => cases hs with
          | cons hx hs =>
            obtain ⟨k, hk, hh⟩ := transfer ((hf.app hx).app (hg.app hx)) hs hw
            exact ⟨k + 1, by omega, .s hh⟩
    | j_left hw =>
      cases hs with
      | cons hx hs => cases hs with
        | cons _ hs =>
          obtain ⟨k, hk, hh⟩ := transfer hx hs hw
          exact ⟨k + 1, by omega, .j_left hh⟩
    | j_right hw =>
      cases hs with
      | cons _ hs => cases hs with
        | cons hy hs =>
          obtain ⟨k, hk, hh⟩ := transfer hy hs hw
          exact ⟨k + 1, by omega, .j_right hh⟩

theorem list_refl (n : Nat) (xs : List Code) : List.Forall₂ (CostDemand n) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (refl n x) ih

theorem of_head_transfer (n : Nat) (t u : Code)
    (h : ∀ m ≤ n, ∀ args, Within m t args → ∃ k, k ≤ m ∧ Within k u args) :
    CostDemand n t u := by
  apply of_observe
  intro m hm args ys hargs hw
  obtain ⟨k, hk, hr⟩ := h m hm args hw
  obtain ⟨l, hl, hs⟩ := (refl k u).observe
    (hargs.imp (fun _ _ ht => ht.antitone (Nat.sub_le_sub_right hk 1))) hr
  exact ⟨l, hl.trans hk, hs⟩

theorem app_arg {n : Nat} {f g x y : Code} (hf : CostDemand n f g)
    (hx : CostDemand (n - 1) x y) : CostDemand n (.app f x) (.app g y) := by
  apply of_observe
  intro m hm args ys hargs hw
  cases hw with
  | app hr =>
    obtain ⟨k, hk, hs⟩ := (hf.antitone (Nat.le_trans (Nat.le_succ _) hm)).observe
      (.cons (hx.antitone (by omega)) (hargs.imp (fun _ _ h => h.antitone (by omega)))) hr
    exact ⟨k + 1, by omega, .app hs⟩

theorem trans {n : Nat} {t u v : Code} (htu : CostDemand n t u) (huv : CostDemand n u v) :
    CostDemand n t v := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih htu.down huv.down, ?_⟩
    intro xs ys hs hw
    obtain ⟨k, hk, hh⟩ := htu.observe (list_refl n xs) hw
    obtain ⟨l, hl, hh'⟩ := huv.observe_le hk hs hh
    exact ⟨l, hl.trans hk, hh'⟩

theorem list_trans {n : Nat} {xs ys zs : List Code}
    (hxy : List.Forall₂ (CostDemand n) xs ys) (hyz : List.Forall₂ (CostDemand n) ys zs) :
    List.Forall₂ (CostDemand n) xs zs := by
  induction hxy generalizing zs with
  | nil => cases hyz; exact .nil
  | cons h ht ih =>
    cases hyz with
    | cons h' ht' => exact .cons (h.trans h') (ih ht')

theorem complete {t u : Code} (h : ∀ n, CostDemand n t u) : Less t u := by
  apply HeadLess.contextual
  intro xs hs
  obtain ⟨n, hn⟩ := hs.bounded
  obtain ⟨k, _, hk⟩ := (h n).observe (list_refl (n - 1) xs) hn
  exact hk.succeeds

theorem eval {α : Type} {n : Nat} {env target : α → Code}
    (h : ∀ v, CostDemand n (env v) (target v)) (t : HeadExpr α) :
    CostDemand n (t.instantiate env) (t.instantiate target) := by
  induction t with
  | var v => exact h v
  | const t => exact refl n t
  | app f x ihf ihx => exact ihf.app ihx

end CostDemand
end Hstar.Observation
