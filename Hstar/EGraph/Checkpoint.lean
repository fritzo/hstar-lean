module

public import Hstar.EGraph.LibraryCost

/-!
# Storage certificates before full Horn saturation

At an inference checkpoint, close just the reflexive and transitive order.
This also applies to a union of partial tables from several workers.
-/

@[expose] public section
namespace Hstar.EGraph.Horn

open Compression

variable {u v : Finset Term} {rs ss : Library} {d e w : Table}

def finish (u : Finset Term) (d : Table) : Nat → Table
  | 0 => d
  | t + 1 => step u (theory ∅) (finish u d t)

def orderTable (u : Finset Term) (d : Table) := finish u d (u.card ^ 2)

theorem seed_le (u : Finset Term) (d : Table) (t : Nat) : d ⊆ finish u d t := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih => exact fun _ h => mem_step.mpr (.inl (ih h))

theorem finish_le (hd : d ⊆ e) (he : step u (theory ∅) e ⊆ e) (t : Nat) :
    finish u d t ⊆ e := by
  induction t with
  | zero => exact hd
  | succ t ih => exact Finset.Subset.trans (step_mono (by rfl) (by rfl) ih) he

theorem order_subset (hd : Covered d u) : orderTable u d ⊆ u ×ˢ u :=
  finish_le hd (fun _ h => (mem_step.mp h).elim id And.left) _

theorem order_fixed (hd : Covered d u) : step u (theory ∅) (orderTable u d) ⊆ orderTable u d := by
  have progress (t : Nat) (h : ¬ finish u d (t + 1) ⊆ finish u d t) :
      t + 1 ≤ (finish u d (t + 1)).card := by
    induction t with
    | zero =>
      have hlt := Finset.card_lt_card (show finish u d 0 ⊂ finish u d 1 from
        ⟨fun _ ha => mem_step.mpr (.inl ha), h⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
    | succ t ih =>
      have hlt := Finset.card_lt_card (show finish u d (t + 1) ⊂ finish u d (t + 2) from
        ⟨fun _ ha => mem_step.mpr (.inl ha), h⟩)
      have := ih fun he => h (step_mono (by rfl) (by rfl) he)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
  by_contra hn
  have hl := progress (u.card ^ 2) hn
  have hu := Finset.card_le_card (finish_le (u := u) (e := u ×ˢ u) hd
    (fun _ h => (mem_step.mp h).elim id And.left) (u.card ^ 2 + 1))
  rw [Finset.card_product, ← sq] at hu
  omega

theorem order_mono (hu : u ⊆ v) (he : Covered e v) (hd : d ⊆ e) :
    orderTable u d ⊆ orderTable v e :=
  finish_le (Finset.Subset.trans hd (seed_le _ _ _))
    (Finset.Subset.trans (step_mono hu (by rfl) (by rfl)) (order_fixed he)) _

theorem order_db (hd : d ⊆ db u rs) : orderTable u d ⊆ db u rs :=
  finish_le hd (Finset.Subset.trans
    (step_mono (by rfl) (Finset.insert_subset_insert _ (Finset.insert_subset_insert _
      (Finset.empty_subset rs))) (by rfl)) (fixed u (theory rs)).le) _

def key (u : Finset Term) (d : Table) (a : Term) :=
  u.filter fun b => (a, b) ∈ orderTable u d

theorem key_eq (hd : Covered d u) {a b : Term} (ha : a ∈ u) (hb : b ∈ u) :
    key u d a = key u d b ↔ (a, b) ∈ orderTable u d ∧ (b, a) ∈ orderTable u d := by
  have diag {x : Term} (hx : x ∈ u) : x ∈ key u d x := by
    have sub : db u ∅ ⊆ orderTable u d := least (order_fixed hd) _
    exact Finset.mem_filter.mpr ⟨hx, sub (diagonal hx)⟩
  have tr {x y z : Term} (hx : x ∈ u) (hy : y ∈ u) (hz : z ∈ u)
      (hxy : (x, y) ∈ orderTable u d) (hyz : (y, z) ∈ orderTable u d) :
      (x, z) ∈ orderTable u d := by
    apply order_fixed hd
    refine mem_step.mpr (.inr ⟨Finset.mem_product.mpr ⟨hx, hz⟩, transRule,
      by simp [theory], (x, y, z), by simp [assignments, hx, hy, hz], ?_, rfl⟩)
    simp [transRule, inst, Pattern.eval, hxy, hyz]
  constructor
  · intro he
    have ma := diag ha
    have mb := diag hb
    rw [he] at ma
    rw [← he] at mb
    exact ⟨(Finset.mem_filter.mp mb).2, (Finset.mem_filter.mp ma).2⟩
  · rintro ⟨hab, hba⟩
    ext c
    simp only [key, Finset.mem_filter]
    exact and_congr_right fun hc => ⟨tr hb ha hc hba, tr ha hb hc hab⟩

theorem key_mono (names : Nat) (hw : Covered w u) (hu : u ⊆ v)
    (hd : Covered d u) (he : Covered e v) (sub : d ⊆ e) :
    nodes names w (key v e) ≤ nodes names w (key u d) := by
  apply nodes_le hw
  intro a ha b hb eq
  obtain ⟨h₁, h₂⟩ := (key_eq hd ha hb).mp eq
  have h := order_mono hu he sub
  exact (key_eq he (hu ha) (hu hb)).mpr ⟨h h₁, h h₂⟩

theorem final_key (u : Finset Term) (rs : Library) : key u (db u rs) = row u rs := by
  have h : orderTable u (db u rs) = db u rs :=
    Finset.Subset.antisymm (order_db (by rfl)) (seed_le _ _ _)
  funext a
  simp [key, row, h]

def checkpoint (u : Finset Term) (rs : Library) (t : Nat) := key u (run u (theory rs) t)

theorem checkpoint_mono (names : Nat) (hw : Covered w u) (hu : u ⊆ v)
    (hr : rs ⊆ ss) {t s : Nat} (ht : t ≤ s) :
    nodes names w (checkpoint v ss s) ≤ nodes names w (checkpoint u rs t) := by
  apply key_mono names hw hu (run_subset _ _ _) (run_subset _ _ _)
  refine Finset.Subset.trans (run_mono hu (Finset.insert_subset_insert _
    (Finset.insert_subset_insert _ hr)) t) ?_
  exact (monotone_nat_of_le_succ (grows v (theory ss))) ht

theorem checkpoint_bound (names : Nat) (hw : Covered w u) (rs : Library) (t : Nat) :
    nodes names w (row u rs) ≤ nodes names w (checkpoint u rs t) := by
  rw [← final_key]
  exact key_mono names hw (by rfl) (run_subset _ _ _) (run_subset _ _ _)
    (least (fixed u (theory rs)).le _)

theorem partial_sound (hd : Covered d u) (hs : ∀ p ∈ d, Valid p) :
    ∀ a ∈ u, ∀ b ∈ u, key u d a = key u d b → denoteTerm a = denoteTerm b := by
  have sound (t : Nat) : ∀ p ∈ finish u d t, Valid p := by
    induction t with
    | zero => exact hs
    | succ t ih =>
      intro a ha
      rcases mem_step.mp ha with h | ⟨_, r, hr, e, _, hb, rfl⟩
      · exact ih _ h
      · exact theory_sound (rs := ∅) (by simp) r hr e fun q hq => ih _ (hb q hq)
  intro a ha b hb eq
  obtain ⟨ab, ba⟩ := (key_eq hd ha hb).mp eq
  exact le_antisymm (sound _ _ ab) (sound _ _ ba)

theorem checkpoint_sound (hs : ∀ r ∈ rs, r.Sound) (t : Nat) :
    ∀ a ∈ u, ∀ b ∈ u, checkpoint u rs t a = checkpoint u rs t b →
      denoteTerm a = denoteTerm b :=
  partial_sound (run_subset _ _ _) (run_sound (theory_sound hs) _)

theorem checkpoint_final (u : Finset Term) (rs : Library) {t : Nat} (ht : u.card ^ 2 ≤ t) :
    checkpoint u rs t = row u rs := by
  have eq : run u (theory rs) t = db u rs := Finset.Subset.antisymm
    (least (fixed u (theory rs)).le _) (monotone_nat_of_le_succ (grows u (theory rs)) ht)
  rw [checkpoint, eq, final_key]

end Hstar.EGraph.Horn
