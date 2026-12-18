module

public import Hstar.Diffusion.Quadratic.PredicateLimit

/-!
# Compiling finite lists of binary Horn clauses into probability gates

One list is supplied per binary label and conclusion. A missing premise means
the argument is unrestricted. Proposals can be ordered by an external search.
Only the soundness of retained implications and separations matters.

-/

@[expose] public section
namespace Hstar.Diffusion.Quadratic

variable {A B X E I : Type}

/-- A clause body testing independent inputs. -/
structure Rectangle (I : Type) where
  left : Option I
  right : Option I
  deriving DecidableEq, Repr

namespace Rectangle

def test (P : I → Set X) : Option I → X → Prop
  | none, _ => True
  | some i, x => x ∈ P i

def holds (P : I → Set X) (c : Rectangle I) (x y : X) : Prop :=
  test P c.left x ∧ test P c.right y

def gate : Rectangle I → Gate I
  | ⟨none, none⟩ => .all
  | ⟨some i, none⟩ => .left i
  | ⟨none, some j⟩ => .right j
  | ⟨some i, some j⟩ => .both i j

theorem hits (P : I → Set X) (c : Rectangle I) (x y : X) :
    c.gate.hits P x y ↔ holds P c x y := by
  rcases c with ⟨_|i, _|j⟩ <;> simp [gate, Gate.hits, holds, test]

theorem valid (P : I → Set X) (c : Rectangle I) : c.gate.valid P := by
  rcases c with ⟨_|i, _|j⟩ <;> trivial

/-- Boolean evidence for incompatible predicates. False includes unknown. -/
def Separates (P : I → Set X) (sep : I → I → Bool) : Prop :=
  ∀ i j, sep i j → ∀ x ∈ P i, x ∉ P j

def apartSide (sep : I → I → Bool) : Option I → Option I → Bool
  | some i, some j => sep i j
  | _, _ => false

def apart (sep : I → I → Bool) (c d : Rectangle I) : Bool :=
  apartSide sep c.left d.left || apartSide sep c.right d.right

variable {P : I → Set X} {sep : I → I → Bool}

private theorem side_sound (h : Separates P sep) {i j : Option I}
    (ha : apartSide sep i j) {x : X} (hi : test P i x) (hj : test P j x) : False := by
  cases i <;> cases j <;> first | contradiction | exact h _ _ ha x hi hj

theorem apart_sound (h : Separates P sep) {c d : Rectangle I} (ha : apart sep c d)
    {x y : X} (hc : holds P c x y) (hd : holds P d x y) : False := by
  rcases Bool.or_eq_true_iff.mp ha with hl | hr
  · exact side_sound h hl hc.1 hd.1
  · exact side_sound h hr hc.2 hd.2

/-- Greedy packing, with the last proposal having highest priority. -/
def pack (sep : I → I → Bool) : List (Rectangle I) → List (Rectangle I)
  | [] => []
  | c :: cs =>
    let ds := pack sep cs
    if ds.all (apart sep c) then c :: ds else ds

theorem pack_subset (sep : I → I → Bool) (cs : List (Rectangle I)) : pack sep cs ⊆ cs := by
  induction cs with
  | nil => exact List.Subset.refl _
  | cons c cs ih =>
    intro d hd
    simp only [pack] at hd
    split at hd
    · rcases List.mem_cons.mp hd with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih hd)

def sum : List (Rectangle I) → Gate I
  | [] => .miss
  | c :: cs => .disjoint c.gate (sum cs)

theorem sum_hits (P : I → Set X) (cs : List (Rectangle I)) (x y : X) :
    (sum cs).hits P x y ↔ ∃ c ∈ cs, holds P c x y := by
  induction cs with
  | nil => simp [sum, Gate.hits]
  | cons c cs ih => simp [sum, Gate.hits, hits, ih]

theorem pack_valid (h : Separates P sep) (cs : List (Rectangle I)) :
    (sum (pack sep cs)).valid P := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    rw [pack]
    split
    · next ha =>
      refine ⟨valid P c, ih, ?_⟩
      intro x y hc hd
      obtain ⟨d, hmem, hd'⟩ := (sum_hits _ _ _ _).mp hd
      exact apart_sound h (List.all_eq_true.mp ha d hmem) ((hits _ _ _ _).mp hc) hd'
    · exact ih

def alternatives : List (Rectangle I) → Gate I
  | [] => .miss
  | c :: cs => .best c.gate (alternatives cs)

/-- Combine one proof testing only the left draw with one testing only the
right draw. These tests are independent even when they use the same index. -/
def independent (cs : List (Rectangle I)) : Gate I :=
  match cs.findSome? (fun c => if c.right.isNone then c.left else none),
        cs.findSome? (fun c => if c.left.isNone then c.right else none) with
  | some i, some j => .either i j
  | _, _ => .miss

theorem independent_valid (P : I → Set X) (cs : List (Rectangle I)) :
    (independent cs).valid P := by
  unfold independent
  split <;> trivial

private theorem found {cs : List (Rectangle I)} {f : Rectangle I → Option I} {i : I}
    (h : cs.findSome? f = some i) : ∃ c ∈ cs, f c = some i := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases he : f c with
    | none =>
      obtain ⟨d, hd, hd'⟩ := ih (by simpa [he] using h)
      exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
    | some j => exact ⟨c, List.mem_cons_self, by simpa [he] using h⟩

theorem independent_sound (P : I → Set X) (cs : List (Rectangle I)) (x y : X)
    (h : (independent cs).hits P x y) : ∃ c ∈ cs, holds P c x y := by
  unfold independent at h
  split at h
  · next i j hi hj =>
    rcases h with hx | hy
    · obtain ⟨⟨l, r⟩, hm, he⟩ := found hi
      refine ⟨_, hm, ?_⟩
      cases r <;> simp at he
      simp [holds, he, test, hx]
    · obtain ⟨⟨l, r⟩, hm, he⟩ := found hj
      refine ⟨_, hm, ?_⟩
      cases l <;> simp at he
      simp [holds, he, test, hy]
  · contradiction

/-- Keep even the singleton alternatives rejected by the greedy packing. -/
def compile (sep : I → I → Bool) (cs : List (Rectangle I)) : Gate I :=
  .best (alternatives cs) (.best (sum (pack sep cs)) (independent cs))

theorem compile_valid (h : Separates P sep) (cs : List (Rectangle I)) :
    (compile sep cs).valid P := by
  refine ⟨?_, pack_valid h cs, independent_valid P cs⟩
  induction cs with
  | nil => trivial
  | cons c _ ih => exact ⟨valid P c, ih⟩

theorem compile_hits (P : I → Set X) (sep : I → I → Bool) (cs : List (Rectangle I))
    (x y : X) : (compile sep cs).hits P x y ↔ ∃ c ∈ cs, holds P c x y := by
  have ha : (alternatives cs).hits P x y ↔ ∃ c ∈ cs, holds P c x y := by
    induction cs with
    | nil => simp [alternatives, Gate.hits]
    | cons c cs ih => simp [alternatives, Gate.hits, hits, ih]
  simp only [compile, Gate.hits, ha, sum_hits]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨c, hc, hx⟩ | h)
  · exact h
  · exact ⟨c, pack_subset sep cs hc, hx⟩
  · exact independent_sound P cs x y h

end Rectangle

namespace PredicateTable

variable {M : Algebra A B X} (T : PredicateTable M I)

/-- Extend any table, retaining all old bounds. -/
def extend (sep : I → I → Bool) (hs : Rectangle.Separates T.event sep)
    (cs : I → B → List (Rectangle I))
    (hc : ∀ i b, ∀ c ∈ cs i b, ∀ x y, c.holds T.event x y → M.op b x y ∈ T.event i) :
    PredicateTable M I where
  event := T.event
  gen := T.gen
  gen_sound := T.gen_sound
  rule i b := .best (T.rule i b) (Rectangle.compile sep (cs i b))
  valid i b := ⟨T.valid i b, Rectangle.compile_valid hs _⟩
  sound i b x y h := by
    rcases h with old | new
    · exact T.sound i b x y old
    obtain ⟨c, hm, hh⟩ := (Rectangle.compile_hits _ _ _ _ _).mp new
    exact hc i b c hm x y hh

variable (sep : I → I → Bool) (hs : Rectangle.Separates T.event sep)
  (cs : I → B → List (Rectangle I))
  (hc : ∀ i b, ∀ c ∈ cs i b, ∀ x y, c.holds T.event x y → M.op b x y ∈ T.event i)
  (G : Grammar A B) {N : ℕ} {v : I → ℝ}

theorem extend_iter (h : T.Floors G N v) (k : ℕ) :
    T.iter G v k ≤ (T.extend sep hs cs hc).iter G v k := by
  let U := T.extend sep hs cs hc
  have hu : U.Floors G N v := h
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    intro i
    rw [iter, iter]
    refine max_le_max (ih i) (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ G.valid.1))
    apply Law.mono
    intro b
    exact (Gate.mono (fun j => ((T.iter_sound G h k) j).1) ih
      (U.iter_sound G hu k).le_one (T.rule i b)).trans (le_max_left _ _)

theorem extend_rate (h : T.Floors G N v) (k : ℕ) (l r : B → I) :
    rate G l r ((T.extend sep hs cs hc).iter G v k) ≤ rate G l r (T.iter G v k) :=
  rate_antitone G l r (T.extend_iter sep hs cs hc G h k)

end PredicateTable

end Hstar.Diffusion.Quadratic
