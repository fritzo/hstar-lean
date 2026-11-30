module

public import Hstar.Head.Replay
import Hstar.Head.Readback
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Basic

/-!
# Finite computational demands

The index measures the original computation only. The replacement is a
semantic value and may take arbitrarily many compiled head steps. A demand
also permits related replacements of all stack arguments, so it retains
the interactions needed when a head argument is duplicated.
-/

@[expose] public section

namespace Hstar.Observation

open Behavior (applyList)

def Demand : Nat → Code → Behavior → Prop
  | 0, _, _ => True
  | n + 1, t, u => Demand n t u ∧
      ∀ (xs : List Code) (ys : List Behavior), List.Forall₂ (Demand n) xs ys →
        Within (n + 1) t xs → applyList u ys = ⊤

namespace Demand

theorem down {n : Nat} {t : Code} {u : Behavior} (h : Demand (n + 1) t u) :
    Demand n t u := h.1

theorem antitone {n m : Nat} {t : Code} {u : Behavior} (h : Demand n t u) (hm : m ≤ n) :
    Demand m t u := by
  induction n with
  | zero => have he : m = 0 := Nat.eq_zero_of_le_zero hm; subst m; trivial
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he | hl
    · subst m; exact h
    · exact ih h.down (Nat.le_of_lt_succ hl)

theorem observe {n : Nat} {t : Code} {u : Behavior} (h : Demand n t u)
    {xs : List Code} {ys : List Behavior} (hs : List.Forall₂ (Demand (n - 1)) xs ys)
    (hw : Within n t xs) : applyList u ys = ⊤ := by
  cases n with
  | zero => cases hw
  | succ n => exact h.2 xs ys hs hw

theorem observe_le {n m : Nat} {t : Code} {u : Behavior} (h : Demand n t u)
    (hm : m ≤ n) {xs : List Code} {ys : List Behavior}
    (hs : List.Forall₂ (Demand n) xs ys) (hw : Within m t xs) : applyList u ys = ⊤ :=
  (h.antitone hm).observe
    (hs.imp (fun _ _ hh => hh.antitone ((Nat.sub_le m 1).trans hm))) hw

theorem mono {n : Nat} {t : Code} {u v : Behavior} (h : Demand n t u) (huv : u ≤ v) :
    Demand n t v := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih h.down, ?_⟩
    intro xs ys hs hw
    apply _root_.le_top.antisymm
    rw [← h.observe hs hw]
    exact Behavior.applyList_mono huv ys

/-- Related functions and arguments may be applied without spending target fuel. -/
theorem app {n : Nat} {f x : Code} {g y : Behavior}
    (hf : Demand n f g) (hx : Demand n x y) : Demand n (.app f x) (Behavior.app g y) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.down hx.down, ?_⟩
    intro xs ys hs hw
    cases hw with
    | app hw =>
      change applyList g (y :: ys) = ⊤
      apply hf.down.observe ?_ hw
      exact .cons (hx.down.antitone (Nat.sub_le _ _))
        (hs.imp (fun _ _ h => h.antitone (Nat.sub_le _ _)))

/-- Every code preserves finite demands on its arguments, including duplication. -/
theorem refl (n : Nat) (t : Code) : Demand n t (Behavior.ofCode t) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih t, ?_⟩
    intro xs ys hs hw
    have transfer {a : Code} {b : Behavior} {as : List Code} {bs : List Behavior}
        (ha : Demand n a b) (hargs : List.Forall₂ (Demand n) as bs)
        (hh : Within n a as) : applyList b bs = ⊤ :=
      ha.observe (hargs.imp (fun _ _ h => h.antitone (Nat.sub_le _ _))) hh
    cases hw with
    | top => exact Behavior.applyList_top _
    | app hw =>
      change applyList (Behavior.ofCode _) (Behavior.ofCode _ :: ys) = ⊤
      exact transfer (ih _) (.cons (ih _) hs) hw
    | k hw =>
      cases hs with
      | cons hx hs => cases hs with
        | cons _ hs =>
          change applyList (Behavior.app (Behavior.app (Algebra.denote .k) _) _) _ = ⊤
          rw [Behavior.k_apply]
          exact transfer hx hs hw
    | i hw =>
      cases hs with
      | cons hx hs =>
        change applyList (Behavior.app (Behavior.ofCode .ident) _) _ = ⊤
        rw [Behavior.primitive_i_eq, Behavior.identity_apply]
        exact transfer hx hs hw
    | b hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hg hs => cases hs with
          | cons hx hs =>
            change applyList (Behavior.app (Behavior.app (Behavior.app
              (Behavior.ofCode .compose) _) _) _) _ = ⊤
            rw [Behavior.primitive_b_eq]
            change applyList (Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b) _) _) _) _ = ⊤
            rw [Algebra.b_apply]
            exact transfer (hf.app (hg.app hx)) hs hw
    | w hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hx hs =>
          change applyList (Behavior.app (Behavior.app (Behavior.ofCode .copy) _) _) _ = ⊤
          rw [Behavior.primitive_w_eq]
          change applyList (Algebra.app (Algebra.app (Algebra.denote .w) _) _) _ = ⊤
          rw [Algebra.w_apply]
          exact transfer ((hf.app hx).app hx) hs hw
    | s hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hg hs => cases hs with
          | cons hx hs =>
            change applyList (Algebra.app (Algebra.app (Algebra.app (Algebra.denote .s) _) _) _) _ = ⊤
            rw [Algebra.s_apply]
            exact transfer ((hf.app hx).app (hg.app hx)) hs hw
    | j_left hw =>
      cases hs with
      | cons hx hs => cases hs with
        | cons _hy hs =>
          change applyList (Behavior.app (Behavior.app (Algebra.denote .j) _) _) _ = ⊤
          rw [Behavior.j_apply]
          apply _root_.le_top.antisymm
          rw [← transfer hx hs hw]
          exact Behavior.applyList_mono le_sup_left _
    | j_right hw =>
      cases hs with
      | cons _hx hs => cases hs with
        | cons hy hs =>
          change applyList (Behavior.app (Behavior.app (Algebra.denote .j) _) _) _ = ⊤
          rw [Behavior.j_apply]
          apply _root_.le_top.antisymm
          rw [← transfer hy hs hw]
          exact Behavior.applyList_mono le_sup_right _

theorem list_refl (n : Nat) (xs : List Code) :
    List.Forall₂ (Demand n) xs (xs.map Behavior.ofCode) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (refl n x) ih

theorem complete {t : Code} {u : Behavior} (h : ∀ n, Demand n t u) : Behavior.ofCode t ≤ u := by
  induction u using Quotient.inductionOn with | h u
  change Less t u
  apply (less_iff_probes t u).mpr
  intro args hp
  obtain ⟨k, hk⟩ := hp
  obtain ⟨n, hn⟩ := hk.bounded
  have he := (h n).observe (list_refl (n - 1) _) hn
  change applyList (Behavior.ofCode u) _ = ⊤ at he
  have hne : Behavior.ofCode (u.applyArgs (args ++ List.replicate k .top)) ≠ ⊥ := by
    rw [Behavior.ofCode_applyArgs, he]
    exact _root_.top_ne_bot
  obtain ⟨j, hj⟩ := (converges_applyArgs _ _).mp
    ((Behavior.converges_iff_ne_bot _).mpr hne)
  exact ⟨k + j, by
    simpa only [List.append_assoc, List.replicate_append_replicate] using hj⟩

theorem eval {α : Type} {n : Nat} {env : α → Code} {target : α → Behavior}
    (h : ∀ v, Demand n (env v) (target v)) (t : HeadExpr α) :
    Demand n (t.instantiate env) (t.eval target) := by
  induction t with
  | var v => exact h v
  | const t => exact refl n t
  | app f x ihf ihx => exact ihf.app ihx

theorem exists_source (n : Nat) (u : Behavior) : ∃ t, Demand n t u := by
  obtain ⟨t, ht⟩ := Behavior.exists_term u
  refine ⟨.ofTerm t, ?_⟩
  rw [← ht, Behavior.denote_eq]
  exact refl n _

theorem list_exists_source (n : Nat) (ys : List Behavior) :
    ∃ xs, List.Forall₂ (Demand n) xs ys := by
  induction ys with
  | nil => exact ⟨[], .nil⟩
  | cons y ys ih =>
    obtain ⟨x, hx⟩ := exists_source n y
    obtain ⟨xs, hs⟩ := ih
    exact ⟨x :: xs, .cons hx hs⟩

end Demand

theorem Within.append {n : Nat} {t : Code} {args : List Code} (h : Within n t args)
    (tail : List Code) : Within n t (args ++ tail) := by
  induction h with
  | top => exact .top _
  | app _ ih => exact .app ih
  | s _ ih => exact .s ih
  | k _ ih => exact .k ih
  | i _ ih => exact .i ih
  | b _ ih => exact .b ih
  | w _ ih => exact .w ih
  | j_left _ ih => exact .j_left ih
  | j_right _ ih => exact .j_right ih

namespace Demand

/-- It suffices to retain traces on stacks with one fixed-length prefix.
Shorter stacks are handled by extensionality; longer ones retain their tail. -/
theorem top_of_full_prefix {n : Nat} {t : Code} {u : Behavior} (k : Nat)
    (hall : ∀ (as : List Code) (bs : List Behavior) (xs : List Code) (ys : List Behavior),
      as.length = k → List.Forall₂ (Demand (n - 1)) as bs →
      List.Forall₂ (Demand (n - 1)) xs ys →
      Within n t (as ++ xs) → applyList u (bs ++ ys) = ⊤)
    {xs : List Code} {ys : List Behavior} (hargs : List.Forall₂ (Demand (n - 1)) xs ys)
    (hw : Within n t xs) : applyList u ys = ⊤ := by
  by_cases hlen : k ≤ xs.length
  · have he := hall (xs.take k) (ys.take k) (xs.drop k) (ys.drop k)
      (by rw [List.length_take, Nat.min_eq_left hlen])
      (List.forall₂_take k hargs) (List.forall₂_drop k hargs)
      (by simpa only [List.take_append_drop] using hw)
    simpa only [List.take_append_drop] using he
  · apply _root_.le_top.antisymm
    apply Behavior.le_of_applyList_fin (k - xs.length)
    intro extra
    rw [Behavior.applyList_top]
    obtain ⟨more, hmore⟩ := list_exists_source (n - 1) (List.ofFn extra).reverse
    have hmorelen : more.length = k - xs.length := by
      rw [hmore.length_eq, List.length_reverse, List.length_ofFn]
    have hfull : (xs ++ more).length = k := by
      rw [List.length_append, hmorelen]
      omega
    have he := hall (xs ++ more) (ys ++ (List.ofFn extra).reverse) [] [] hfull
      (List.rel_append hargs hmore) .nil
      (by simpa only [List.append_nil] using hw.append more)
    rw [List.append_nil, Behavior.applyList_append] at he
    exact he.symm.le

end Demand
end Hstar.Observation
