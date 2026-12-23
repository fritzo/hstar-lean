module

public import Hstar.EGraph.Compression

/-!
# Finite saturation with three-variable Horn rules on closed programs

Scan all assignments each round. Premises read the previous table and
conclusions outside the working set are discarded. The reference algorithm
makes no assumption about the grammar used to select the working set.
-/

@[expose] public section
namespace Hstar.EGraph.Horn

inductive Pattern where
  | x | y | z
  | const (t : Term)
  | app (f a : Pattern)
  deriving DecidableEq

abbrev Env := Term × Term × Term
abbrev Table := Finset (Term × Term)

def Pattern.eval (e : Env) : Pattern → Term
  | .x => e.1
  | .y => e.2.1
  | .z => e.2.2
  | .const t => t
  | .app f a => .app (f.eval e) (a.eval e)

structure Rule where
  body : List (Pattern × Pattern)
  head : Pattern × Pattern
  deriving DecidableEq

def inst (e : Env) := Prod.map (Pattern.eval e) (Pattern.eval e)

def Valid (p : Term × Term) : Prop := denoteTerm p.1 ≤ denoteTerm p.2

def Rule.Sound (r : Rule) : Prop :=
  ∀ e, (∀ p ∈ r.body, Valid (inst e p)) → Valid (inst e r.head)

def assignments (u : Finset Term) := u ×ˢ (u ×ˢ u)

def fire (d : Table) (r : Rule) (e : Env) : Table :=
  if r.body.all (fun p => decide (inst e p ∈ d)) then {inst e r.head} else ∅

def step (u : Finset Term) (rs : Finset Rule) (d : Table) : Table :=
  d ∪ ((u ×ˢ u) ∩ rs.biUnion fun r => (assignments u).biUnion (fire d r))

variable {u v : Finset Term} {rs ss : Finset Rule} {d d' : Table} {p : Term × Term}

theorem mem_step : p ∈ step u rs d ↔ p ∈ d ∨
    p ∈ u ×ˢ u ∧ ∃ r ∈ rs, ∃ e ∈ assignments u,
      (∀ q ∈ r.body, inst e q ∈ d) ∧ p = inst e r.head := by
  have hf (r : Rule) (e : Env) : p ∈ fire d r e ↔
      (∀ q ∈ r.body, inst e q ∈ d) ∧ p = inst e r.head := by
    unfold fire
    split <;> simp_all [List.all_eq_true]
  simp only [step, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, hf]

theorem step_mono (hu : u ⊆ v) (hr : rs ⊆ ss) (hd : d ⊆ d') :
    step u rs d ⊆ step v ss d' := by
  intro a ha
  rw [mem_step] at ha ⊢
  rcases ha with h | ⟨h, r, hr', e, he, hb, eq⟩
  · exact .inl (hd h)
  · exact .inr ⟨Finset.product_subset_product hu hu h, r, hr hr', e,
      Finset.product_subset_product hu (Finset.product_subset_product hu hu) he,
      fun q hq => hd (hb q hq), eq⟩

def run (u : Finset Term) (rs : Finset Rule) : Nat → Table
  | 0 => ∅
  | t + 1 => step u rs (run u rs t)

theorem run_sound (hr : ∀ r ∈ rs, r.Sound) (t : Nat) :
    ∀ p ∈ run u rs t, Valid p := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    intro a ha
    rcases mem_step.mp ha with h | ⟨_, r, hr', e, _, hb, rfl⟩
    · exact ih _ h
    · exact hr r hr' e fun q hq => ih _ (hb q hq)

theorem run_subset (u : Finset Term) (rs : Finset Rule) (t : Nat) :
    run u rs t ⊆ u ×ˢ u := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    intro a ha
    exact (mem_step.mp ha).elim (@ih a) And.left

theorem run_mono (hu : u ⊆ v) (hr : rs ⊆ ss) (t : Nat) :
    run u rs t ⊆ run v ss t := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih => exact step_mono hu hr ih

theorem grows (u : Finset Term) (rs : Finset Rule) (t : Nat) :
    run u rs t ⊆ run u rs (t + 1) :=
  fun _ h => mem_step.mpr (.inl h)

/-- If a scan still adds facts, each previous scan added at least one. -/
theorem progress (t : Nat) (h : run u rs (t + 1) ≠ run u rs t) :
    t + 1 ≤ (run u rs (t + 1)).card := by
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨grows u rs t, Ne.symm h⟩)
  cases t with
  | zero => omega
  | succ t =>
    have prev := progress t fun he => h (congrArg (step u rs) he)
    omega

def closure (u : Finset Term) (rs : Finset Rule) := run u rs (u.card ^ 2)

theorem fixed (u : Finset Term) (rs : Finset Rule) :
    step u rs (closure u rs) = closure u rs := by
  by_contra h
  have h₁ := progress (u := u) (rs := rs) (u.card ^ 2) h
  have h₂ := Finset.card_le_card (run_subset u rs (u.card ^ 2 + 1))
  rw [Finset.card_product, ← sq] at h₂
  omega

theorem least (h : step u rs d ⊆ d) (t : Nat) : run u rs t ⊆ d := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    exact Finset.Subset.trans (step_mono (Finset.Subset.refl _) (Finset.Subset.refl _) ih) h

theorem closure_mono (hu : u ⊆ v) (hr : rs ⊆ ss) : closure u rs ⊆ closure v ss :=
  Finset.Subset.trans (run_mono hu hr _) (least (fixed v ss).le _)

/-- The number of rule and assignment pairs scanned per round, including
unused variables. Body tests and term construction are additional work. -/
theorem scan_count (u : Finset Term) (rs : Finset Rule) :
    (rs ×ˢ assignments u).card = rs.card * u.card ^ 3 := by
  simp [assignments, Finset.card_product, pow_succ, Nat.mul_assoc]

open Pattern

def reflRule : Rule := ⟨[], x, x⟩
def transRule : Rule := ⟨[(x, y), (y, z)], x, z⟩

theorem refl_sound : reflRule.Sound := fun _ _ => le_rfl

theorem trans_sound : transRule.Sound := by
  intro e h
  exact le_trans (h (x, y) (by simp [transRule])) (h (y, z) (by simp [transRule]))

theorem infer {r : Rule} {e : Env} (hr : r ∈ rs) (he : e ∈ assignments u)
    (hb : ∀ q ∈ r.body, inst e q ∈ closure u rs) (hp : inst e r.head ∈ u ×ˢ u) :
    inst e r.head ∈ closure u rs := by
  exact (fixed u rs).le (mem_step.mpr (.inr ⟨hp, r, hr, e, he, hb, rfl⟩))

/-- Include the order laws for every theory. -/
def theory (rs : Finset Rule) := insert reflRule (insert transRule rs)

def db (u : Finset Term) (rs : Finset Rule) := closure u (theory rs)

def row (u : Finset Term) (rs : Finset Rule) (a : Term) :=
  u.filter fun b => (a, b) ∈ db u rs

theorem diagonal {a : Term} (ha : a ∈ u) : (a, a) ∈ db u rs :=
  infer (r := reflRule) (rs := theory rs) (e := (a, a, a)) (by simp [theory])
    (by simp [assignments, ha]) (by simp [reflRule]) (by simp [inst, reflRule, eval, ha])

theorem chain {a b c : Term} (hab : (a, b) ∈ db u rs) (hbc : (b, c) ∈ db u rs) :
    (a, c) ∈ db u rs := by
  have ⟨ha, hb⟩ := Finset.mem_product.mp (run_subset u (theory rs) _ hab)
  have hc := (Finset.mem_product.mp (run_subset u (theory rs) _ hbc)).2
  exact infer (r := transRule) (rs := theory rs) (e := (a, b, c)) (by simp [theory])
    (by simp [assignments, ha, hb, hc])
    (by simp only [transRule, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]; exact ⟨hab, hbc⟩) (by simp [transRule, inst, eval, ha, hc])

theorem row_eq {a b : Term} (ha : a ∈ u) (hb : b ∈ u) :
    row u rs a = row u rs b ↔ (a, b) ∈ db u rs ∧ (b, a) ∈ db u rs := by
  constructor
  · intro he
    have ma : a ∈ row u rs a := Finset.mem_filter.mpr ⟨ha, diagonal ha⟩
    have mb : b ∈ row u rs b := Finset.mem_filter.mpr ⟨hb, diagonal hb⟩
    rw [he] at ma
    rw [← he] at mb
    exact ⟨(Finset.mem_filter.mp mb).2, (Finset.mem_filter.mp ma).2⟩
  · rintro ⟨hab, hba⟩
    ext c
    simp only [row, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨chain hba, chain hab⟩

theorem theory_sound (hr : ∀ r ∈ rs, r.Sound) : ∀ r ∈ theory rs, r.Sound := by
  simpa [theory, refl_sound, trans_sound] using hr

theorem row_sound (hr : ∀ r ∈ rs, r.Sound) :
    ∀ a ∈ u, ∀ b ∈ u, row u rs a = row u rs b → denoteTerm a = denoteTerm b := by
  intro a ha b hb he
  obtain ⟨hab, hba⟩ := (row_eq ha hb).mp he
  have h := run_sound (u := u) (theory_sound hr) (u.card ^ 2)
  exact le_antisymm (h _ hab) (h _ hba)

open Compression

theorem storage_mono {w : Table} (n : Nat) (hw : Covered w u) (hu : u ⊆ v) (hr : rs ⊆ ss) :
    nodes n w (row v ss) ≤ nodes n w (row u rs) := by
  have hd : db u rs ⊆ db v ss :=
    closure_mono hu (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hr))
  apply nodes_le hw
  intro a ha b hb he
  obtain ⟨hab, hba⟩ := (row_eq ha hb).mp he
  exact (row_eq (hu ha) (hu hb)).mpr ⟨hd hab, hd hba⟩

theorem certified {Z : Type} [DecidableEq Z] {w : Table} {n : Nat}
    (hw : Covered w u) (hr : ∀ r ∈ rs, r.Sound) (label : Term → Z)
    (obs : ∀ a ∈ u, ∀ b ∈ u, denoteTerm a = denoteTerm b → label a = label b)
    (check : 10 * nodes n w (row u rs) ≤ 11 * nodes n w label) :
    optimal n w ≤ nodes n w (row u rs) ∧ 10 * nodes n w (row u rs) ≤ 11 * optimal n w :=
  ten_percent hw _ _ (row_sound hr) obs check

/-- A fixed point detected at any round already equals the final table. -/
theorem early_stop {t : Nat} (h : run u rs (t + 1) = run u rs t) :
    run u rs t = closure u rs :=
  Finset.Subset.antisymm (least (fixed u rs).le t) (least h.le _)

/-- Additional rules are redundant at saturation if the old table passes one new scan. -/
theorem same_closure (hr : rs ⊆ ss) (h : step u ss (closure u rs) ⊆ closure u rs) :
    closure u ss = closure u rs :=
  Finset.Subset.antisymm (least h _) (closure_mono (Finset.Subset.refl _) hr)

/-- Split application monotonicity into two three-variable clauses. -/
def leftRule : Rule := ⟨[(x, y)], app x z, app y z⟩
def rightRule : Rule := ⟨[(x, y)], app z x, app z y⟩

theorem left_sound : leftRule.Sound := by
  intro e h
  exact Observation.Behavior.app_mono (h (x, y) (by simp [leftRule])) le_rfl

theorem right_sound : rightRule.Sound := by
  intro e h
  exact Observation.Behavior.app_mono le_rfl (h (x, y) (by simp [rightRule]))

/-- A mixed application can be temporary. Without it, the two clauses may
not suffice to identify equivalent applications on a sparse table. -/
theorem functional (hl : leftRule ∈ rs) (hr : rightRule ∈ rs)
    {a b c d : Term} (ha : a ∈ u) (hb : b ∈ u) (hc : c ∈ u) (hd : d ∈ u)
    (hac : Term.app a c ∈ u) (hbc : Term.app b c ∈ u) (hbd : Term.app b d ∈ u)
    (hab : row u rs a = row u rs b) (hcd : row u rs c = row u rs d) :
    row u rs (.app a c) = row u rs (.app b d) := by
  have left {i l : Term} (hi : i ∈ u) (hj : l ∈ u)
      (hic : Term.app i c ∈ u) (hjc : Term.app l c ∈ u) (h : (i, l) ∈ db u rs) :
      (Term.app i c, Term.app l c) ∈ db u rs :=
    infer (r := leftRule) (rs := theory rs) (e := (i, l, c)) (by simp [theory, hl])
      (by simp [assignments, hi, hj, hc])
      (by simpa [leftRule, inst, eval, db] using h) (Finset.mem_product.mpr ⟨hic, hjc⟩)
  have right {i l : Term} (hi : i ∈ u) (hj : l ∈ u)
      (hbi : Term.app b i ∈ u) (hbj : Term.app b l ∈ u) (h : (i, l) ∈ db u rs) :
      (Term.app b i, Term.app b l) ∈ db u rs :=
    infer (r := rightRule) (rs := theory rs) (e := (i, l, b)) (by simp [theory, hr])
      (by simp [assignments, hi, hj, hb])
      (by simpa [rightRule, inst, eval, db] using h) (Finset.mem_product.mpr ⟨hbi, hbj⟩)
  obtain ⟨ab, ba⟩ := (row_eq ha hb).mp hab
  obtain ⟨cd, dc⟩ := (row_eq hc hd).mp hcd
  exact ((row_eq hac hbc).mpr ⟨left ha hb hac hbc ab, left hb ha hbc hac ba⟩).trans
    ((row_eq hbc hbd).mpr ⟨right hc hd hbc hbd cd, right hd hc hbd hbc dc⟩)

end Hstar.EGraph.Horn
