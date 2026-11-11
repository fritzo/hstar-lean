module

public import Hstar.UnionHead
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Basic

/-! Bounded observations can cross between concrete code and the
zero-cost choice machine without spending any extra head steps. -/

@[expose] public section

namespace Hstar.Observation

def HeadDemand {α β : Type} (source : Nat → α → List α → Prop)
    (target : Nat → β → List β → Prop) : Nat → α → β → Prop
  | 0, _, _ => True
  | n + 1, t, u => HeadDemand source target n t u ∧
      ∀ xs ys, List.Forall₂ (HeadDemand source target n) xs ys → source (n + 1) t xs →
        ∃ k, k ≤ n + 1 ∧ target k u ys

namespace HeadDemand

variable {α β : Type} {source : Nat → α → List α → Prop} {target : Nat → β → List β → Prop}

theorem down {n : Nat} {t : α} {u : β}
    (h : HeadDemand source target (n + 1) t u) : HeadDemand source target n t u := h.1

theorem antitone {n m : Nat} {t : α} {u : β} (h : HeadDemand source target n t u)
    (hm : m ≤ n) : HeadDemand source target m t u := by
  induction n with
  | zero => have he : m = 0 := Nat.eq_zero_of_le_zero hm; subst m; trivial
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he | hl
    · subst m; exact h
    · exact ih h.down (Nat.le_of_lt_succ hl)

theorem observe {n : Nat} {t : α} {u : β}
    (zero : ∀ f args, ¬ source 0 f args)
    (h : HeadDemand source target n t u) {xs : List α} {ys : List β}
    (hs : List.Forall₂ (HeadDemand source target (n - 1)) xs ys) (hw : source n t xs) :
    ∃ k, k ≤ n ∧ target k u ys := by
  cases n with
  | zero => exact (zero _ _ hw).elim
  | succ n => exact h.2 xs ys hs hw

theorem of_observe (n : Nat) (t : α) (u : β)
    (h : ∀ m, m ≤ n → ∀ xs ys, List.Forall₂ (HeadDemand source target (m - 1)) xs ys →
      source m t xs → ∃ k, k ≤ m ∧ target k u ys) : HeadDemand source target n t u := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih (fun m hm => h m (Nat.le_trans hm (Nat.le_succ n))), h (n + 1) (Nat.le_refl _)⟩

end HeadDemand

abbrev IntoUnion := HeadDemand Within WithinUnion
abbrev OutOfUnion := HeadDemand WithinUnion Within

private theorem within_zero (t : Code) (args : List Code) : ¬ Within 0 t args := by
  intro h
  cases h

private theorem union_zero (t : UnionCode) (args : List UnionCode) : ¬ WithinUnion 0 t args :=
  fun h => Nat.not_lt_zero 0 h.cost_pos

namespace IntoUnion

theorem app {n : Nat} {f x : Code} {g y : UnionCode} (hf : IntoUnion n f g) (hx : IntoUnion n x y) :
    IntoUnion n (.app f x) (.app g y) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.down hx.down, ?_⟩
    intro xs ys hs hw
    cases hw with
    | app hw =>
      obtain ⟨k, hk, hh⟩ := HeadDemand.observe within_zero hf.down
        (.cons (HeadDemand.antitone hx.down (Nat.sub_le n 1)) (hs.imp (fun _ _ h => HeadDemand.antitone h (Nat.sub_le n 1)))) hw
      exact ⟨k + 1, by omega, .app hh⟩

/-- Every program preserves the cost relation on all supplied arguments. -/
theorem refl (n : Nat) (t : Code) : IntoUnion n t (.code t) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih t, ?_⟩
    intro xs ys hs hw
    have transfer {a : Code} {b : UnionCode} {as : List Code} {bs : List UnionCode}
        (ha : IntoUnion n a b) (hargs : List.Forall₂ (IntoUnion n) as bs)
        (hh : Within n a as) : ∃ k, k ≤ n ∧ WithinUnion k b bs :=
      HeadDemand.observe within_zero ha (hargs.imp (fun _ _ h => HeadDemand.antitone h (Nat.sub_le n 1))) hh
    cases hw with
    | top => exact ⟨1, le_rfl, .top ys⟩
    | app hw =>
      obtain ⟨k, hk, hh⟩ := transfer (ih _) (.cons (ih _) hs) hw
      exact ⟨k + 1, by omega, .codeApp hh⟩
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
            obtain ⟨k, hk, hh⟩ := transfer (app hf (app hg hx)) hs hw
            exact ⟨k + 1, by omega, .b hh⟩
    | w hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hx hs =>
          obtain ⟨k, hk, hh⟩ := transfer (app (app hf hx) hx) hs hw
          exact ⟨k + 1, by omega, .w hh⟩
    | s hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hg hs => cases hs with
          | cons hx hs =>
            obtain ⟨k, hk, hh⟩ := transfer (app (app hf hx) (app hg hx)) hs hw
            exact ⟨k + 1, by omega, .s hh⟩
    | j_left hw =>
      cases hs with
      | cons hx hs => cases hs with
        | cons _ hs =>
          obtain ⟨k, hk, hh⟩ := transfer hx hs hw
          exact ⟨k + 1, by omega, .jLeft hh⟩
    | j_right hw =>
      cases hs with
      | cons _ hs => cases hs with
        | cons hy hs =>
          obtain ⟨k, hk, hh⟩ := transfer hy hs hw
          exact ⟨k + 1, by omega, .jRight hh⟩

theorem list_refl (n : Nat) (xs : List Code) : List.Forall₂ (IntoUnion n) xs (xs.map UnionCode.code) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (refl n x) ih

end IntoUnion

namespace OutOfUnion

theorem app {n : Nat} {f x : UnionCode} {g y : Code} (hf : OutOfUnion n f g) (hx : OutOfUnion n x y) :
    OutOfUnion n (.app f x) (.app g y) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.down hx.down, ?_⟩
    intro xs ys hs hw
    cases hw with
    | app hw =>
      obtain ⟨k, hk, hh⟩ := HeadDemand.observe union_zero hf.down
        (.cons (HeadDemand.antitone hx.down (Nat.sub_le n 1)) (hs.imp (fun _ _ h => HeadDemand.antitone h (Nat.sub_le n 1)))) hw
      exact ⟨k + 1, by omega, .app hh⟩

/-- Every program preserves the cost relation on all supplied arguments. -/
theorem refl (n : Nat) (t : Code) : OutOfUnion n (.code t) t := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih t, ?_⟩
    intro xs ys hs hw
    have transfer {a : UnionCode} {b : Code} {as : List UnionCode} {bs : List Code}
        (ha : OutOfUnion n a b) (hargs : List.Forall₂ (OutOfUnion n) as bs)
        (hh : WithinUnion n a as) : ∃ k, k ≤ n ∧ Within k b bs :=
      HeadDemand.observe union_zero ha (hargs.imp (fun _ _ h => HeadDemand.antitone h (Nat.sub_le n 1))) hh
    cases hw with
    | top => exact ⟨1, le_rfl, .top ys⟩
    | codeApp hw =>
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
            obtain ⟨k, hk, hh⟩ := transfer (app hf (app hg hx)) hs hw
            exact ⟨k + 1, by omega, .b hh⟩
    | w hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hx hs =>
          obtain ⟨k, hk, hh⟩ := transfer (app (app hf hx) hx) hs hw
          exact ⟨k + 1, by omega, .w hh⟩
    | s hw =>
      cases hs with
      | cons hf hs => cases hs with
        | cons hg hs => cases hs with
          | cons hx hs =>
            obtain ⟨k, hk, hh⟩ := transfer (app (app hf hx) (app hg hx)) hs hw
            exact ⟨k + 1, by omega, .s hh⟩
    | jLeft hw =>
      cases hs with
      | cons hx hs => cases hs with
        | cons _ hs =>
          obtain ⟨k, hk, hh⟩ := transfer hx hs hw
          exact ⟨k + 1, by omega, .j_left hh⟩
    | jRight hw =>
      cases hs with
      | cons _ hs => cases hs with
        | cons hy hs =>
          obtain ⟨k, hk, hh⟩ := transfer hy hs hw
          exact ⟨k + 1, by omega, .j_right hh⟩

theorem list_refl (n : Nat) (xs : List Code) : List.Forall₂ (OutOfUnion n) (xs.map UnionCode.code) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (refl n x) ih

end OutOfUnion

namespace IntoUnion

theorem choice {codes : Set Code} {p : Code} (hp : p ∈ codes) (n : Nat) :
    IntoUnion n p (.choice codes) := by
  apply HeadDemand.of_observe
  intro m _ xs ys hargs hw
  obtain ⟨k, hk, hr⟩ := HeadDemand.observe within_zero (refl m p) hargs hw
  exact ⟨k, hk, .choose hp hr⟩

theorem section_cover {n : Nat} {input sec : Code} {payloads : Set Code}
    (cover : ∀ m ≤ n, ∀ args, Within m input args →
      ∃ p ∈ payloads, ∃ k, k ≤ m ∧ Within k (.app sec p) args) :
    IntoUnion n input (.app (.code sec) (.choice payloads)) := by
  apply HeadDemand.of_observe
  intro m hm xs ys hargs hw
  obtain ⟨p, hp, k, hk, hr⟩ := cover m hm xs hw
  have hl := HeadDemand.observe within_zero (app (refl k sec) (choice hp k))
    (hargs.imp (fun _ _ hh => HeadDemand.antitone hh (Nat.sub_le_sub_right hk 1))) hr
  obtain ⟨l, hl, hr⟩ := hl
  exact ⟨l, Nat.le_trans hl hk, hr⟩

theorem observe_retraction {fuel : Nat} {r input sec : Code} {args : List Code}
    {payloads : Set Code}
    (cover : ∀ m < fuel, ∀ probes, Within m input probes →
      ∃ p ∈ payloads, ∃ k, k ≤ m ∧ Within k (.app sec p) probes)
    (run : Within fuel r (input :: args)) :
    ∃ cost, cost ≤ fuel ∧
      WithinUnion cost (.code r) (.app (.code sec) (.choice payloads) :: args.map UnionCode.code) := by
  have hcover : IntoUnion (fuel - 1) input (.app (.code sec) (.choice payloads)) := by
    apply section_cover
    intro m hm probes h
    cases fuel with
    | zero => cases run
    | succ fuel => exact cover m (by omega) probes h
  exact HeadDemand.observe within_zero (refl fuel r)
    (.cons hcover (list_refl _ _)) run

end IntoUnion

theorem OutOfUnion.observe' {n : Nat} {t : UnionCode} {u : Code} (h : OutOfUnion n t u)
    {xs : List UnionCode} {ys : List Code}
    (hs : List.Forall₂ (OutOfUnion (n - 1)) xs ys) (run : WithinUnion n t xs) :
    ∃ k, k ≤ n ∧ Within k u ys :=
  HeadDemand.observe union_zero h hs run

end Hstar.Observation
