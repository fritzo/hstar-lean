module

public import Mathlib.Order.RelClasses
import Mathlib.Data.Nat.Basic

/-! # Lexicographic ranking certificates for natural counters -/

@[expose] public section

namespace Hstar.Ranking

inductive Change
  | drop
  | weak
  | free
  deriving DecidableEq, Repr

open Change

def Change.holds : Change → Nat → Nat → Prop
  | drop, y, x => y < x
  | weak, y, x => y ≤ x
  | free, _, _ => True

abbrev Rule (d : Nat) := Fin d → Change
abbrev State (d : Nat) := Fin d → Nat

variable {d : Nat}

/-- Child first. One rule must account for all coordinates of the same step. -/
def Step (rs : List (Rule d)) (y x : State d) :=
  ∃ r ∈ rs, ∀ i, (r i).holds (y i) (x i)

def safe (rs : List (Rule d)) (i : Fin d) :=
  rs.all fun r => decide (r i ≠ free)

def rest (rs : List (Rule d)) (i : Fin d) :=
  rs.filter fun r => decide (r i ≠ drop)

/-- At each priority forbid resets in the remaining rules. Discharge
the rules that strictly decrease here. -/
def check (rs : List (Rule d)) : List (Fin d) → Bool
  | [] => rs.isEmpty
  | i :: is => safe rs i && check (rest rs i) is

theorem sound {rs : List (Rule d)} {order : List (Fin d)} (h : check rs order = true) :
    WellFounded (Step rs) := by
  induction order generalizing rs with
  | nil =>
    simp [check] at h
    subst rs
    exact ⟨fun x => .intro x fun y hy => by simp [Step] at hy⟩
  | cons i is ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true _ _ |>.mp h
    have wf := ih ht
    have dec {x y} (hy : Step rs y x) :
        y i < x i ∨ (y i ≤ x i ∧ Step (rest rs i) y x) := by
      obtain ⟨r, hr, hh⟩ := hy
      have hn : r i ≠ free := by simpa using List.all_eq_true.mp hs r hr
      have hi := hh i
      cases he : r i with
      | free => contradiction
      | drop => exact .inl (by simpa [he, Change.holds] using hi)
      | weak =>
        exact .inr ⟨by simpa [he, Change.holds] using hi,
          r, List.mem_filter.mpr ⟨hr, by simp [he]⟩, hh⟩
    have aux (n : Nat) (x : State d) (hx : x i ≤ n) : Acc (Step rs) x := by
      induction n using Nat.strong_induction_on generalizing x with
      | h n smaller =>
        induction x using wf.induction with
        | h x rec =>
          apply Acc.intro
          intro y hy
          rcases dec hy with lt | ⟨le, hr⟩
          · exact smaller _ (lt.trans_le hx) y le_rfl
          · exact rec y hr (le.trans hx)
    exact ⟨fun x => aux _ x le_rfl⟩

def useful (rs : List (Rule d)) (i : Fin d) :=
  safe rs i && rs.any fun r => decide (r i = drop)

def plan (rs : List (Rule d)) : Nat → List (Fin d)
  | 0 => []
  | k + 1 =>
    match (List.finRange d).find? (useful rs) with
    | none => []
    | some i => i :: plan (rest rs i) k

def synthesize (rs : List (Rule d)) := plan rs rs.length

/-- Run a schedule backwards. At a reset no incoming credit is needed.
At a strict decrease reserve one extra unit. -/
def need : List (Rule d) → State d → State d
  | [], z => z
  | r :: rs, z => fun i =>
    match r i with
    | free => 0
    | weak => need rs z i
    | drop => need rs z i + 1

theorem need_step (r : Rule d) (rs : List (Rule d)) (z : State d) (i : Fin d) :
    (r i).holds (need rs z i) (need (r :: rs) z i) := by
  cases h : r i <;> simp [need, h, Change.holds]

theorem need_free {rs : List (Rule d)} {i : Fin d} (h : ∃ r ∈ rs, r i = free)
    (x y : State d) : need rs x i = need rs y i := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    by_cases he : r i = free
    · simp [need, he]
    have ht : ∃ s ∈ rs, s i = free := by simpa [he] using h
    simp only [need, ih ht]

theorem need_flat {rs : List (Rule d)} {i : Fin d} (h : ∀ r ∈ rs, r i ≠ drop) :
    need rs (fun _ => 0) i = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hn := h r (by simp)
    have ht := ih fun s hs => h s (by simp [hs])
    cases he : r i <;> simp_all [need]

/-- When no column can make progress, one pass from the zero target
constructs the initial counters of a repeatable schedule. -/
theorem need_fixed {rs : List (Rule d)} (h : ∀ i, useful rs i = false) :
    need rs (need rs (fun _ => 0)) = need rs (fun _ => 0) := by
  funext i
  by_cases he : ∃ r ∈ rs, r i = free
  · exact need_free he _ _
  have hs : safe rs i = true := List.all_eq_true.mpr fun r hr =>
    decide_eq_true fun h => he ⟨r, hr, h⟩
  have hd : ∀ r ∈ rs, r i ≠ drop := by simpa [useful, hs] using h i
  have same (xs : List (Rule d)) (x y : State d) (eq : x i = y i) :
      need xs x i = need xs y i := by
    induction xs with
    | nil => exact eq
    | cons _ _ ih => simp only [need, ih]
  exact same _ _ _ (need_flat hd)

theorem inaccessible {rs xs : List (Rule d)} (sub : xs ⊆ rs) (hne : xs ≠ [])
    {z : State d} (hz : need xs z = z) : ¬ Acc (Step rs) z := by
  have loop (x) (hx : Acc (Step rs) x) (ys : List (Rule d)) (hs : ys ⊆ rs)
      (eq : need ys z = x) : False := by
    induction hx generalizing ys with
    | intro x _ ih =>
      have next (r : Rule d) (us : List (Rule d)) (hu : r :: us ⊆ rs)
          (he : need (r :: us) z = x) : False := by
        have ht : Step rs (need us z) x := by
          rw [← he]
          exact ⟨r, hu (by simp), need_step r us z⟩
        exact ih _ ht us
          (fun _ hm => hu (List.mem_cons_of_mem _ hm)) rfl
      cases ys with
      | cons r us => exact next r us hs eq
      | nil =>
        cases xs with
        | nil => contradiction
        | cons r us => exact next r us sub (hz.trans eq)
  exact fun h => loop z h [] (by simp) rfl

def remaining (rs : List (Rule d)) : List (Fin d) → List (Rule d)
  | [] => rs
  | i :: is => remaining (rest rs i) is

def seed (rs : List (Rule d)) := need rs (fun _ => 0)

/-- Search either passes the independent checker or returns a nonempty
subschedule that repeats from its computed seed. -/
theorem plan_result {rs : List (Rule d)} (k : Nat) (hk : rs.length ≤ k) :
    check rs (plan rs k) = true ∨
      let xs := remaining rs (plan rs k)
      xs.Sublist rs ∧ xs ≠ [] ∧ need xs (seed xs) = seed xs := by
  induction k generalizing rs with
  | zero =>
    have : rs = [] := by simpa using hk
    subst rs
    exact .inl rfl
  | succ k ih =>
    rw [plan]
    split
    · next hn =>
        have h : ∀ i, useful rs i = false := fun i =>
          by simpa using List.find?_eq_none.mp hn i (by simp)
        by_cases e : rs = []
        · subst rs
          exact .inl rfl
        · exact .inr ⟨List.Sublist.refl _, e, need_fixed h⟩
    · next i hi =>
        have hu := List.find?_some hi
        unfold useful at hu
        obtain ⟨hs, hd⟩ := Bool.and_eq_true _ _ |>.mp hu
        obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hd
        have heq : r i = drop := by simpa using he
        have sub : (rest rs i).Sublist rs := List.filter_sublist
        have hl : (rest rs i).length < rs.length := by
          apply lt_of_le_of_ne sub.length_le
          intro eq
          have hm : r ∈ rest rs i := (sub.eq_of_length eq).symm ▸ hr
          simp [rest, heq] at hm
        rcases ih (rs := rest rs i) (by omega) with ok | ⟨ht, hn, he⟩
        · exact .inl ((Bool.and_eq_true _ _).mpr ⟨hs, ok⟩)
        · exact .inr ⟨ht.trans sub, hn, he⟩

def schedule (rs : List (Rule d)) := remaining rs (synthesize rs)

theorem failure {rs : List (Rule d)} (h : check rs (synthesize rs) = false) :
    (schedule rs).Sublist rs ∧ schedule rs ≠ [] ∧
      need (schedule rs) (seed (schedule rs)) = seed (schedule rs) :=
  (plan_result (rs := rs) _ le_rfl).resolve_left (by simpa [synthesize] using h)

theorem synthesize_iff (rs : List (Rule d)) :
    check rs (synthesize rs) = true ↔ WellFounded (Step rs) := by
  refine ⟨sound, fun wf => ?_⟩
  by_contra h
  obtain ⟨hs, hn, he⟩ := failure (rs := rs) (by simpa using h)
  exact inaccessible hs.subset hn he (wf.apply _)

end Hstar.Ranking
