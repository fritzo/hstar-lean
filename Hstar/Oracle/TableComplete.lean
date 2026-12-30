module

public import Hstar.Oracle.TableExamples

/-! # Completeness for all conjunctions of the nine laws
-/

@[expose] public section
namespace Hstar.Observation.Completion.TableLaws
open Law

def OnCube (t : Law → Prop) (c : Law) :=
  ∀ p : Cube → Cube, Monotone p → (∀ i, t i → Holds p i) → Holds p c

def Entails (s : Law → Prop) (c : Law) :=
  ∀ t : Law → Prop, Closed t → (∀ i, s i → t i) → t c

variable {s t : Law → Prop} {c : Law}

private theorem OnCube.hit (h : OnCube t c) {l : List Law} (u : Example l) (m : c ∈ l) :
    ∃ i ∈ l, t i := by
  obtain ⟨p,f,d⟩ := u
  by_contra b
  exact (d _).mp (h p f fun i v => (d i).mpr fun k => b ⟨i,k,v⟩) m

theorem Closed.reflect (d : Closed t) (h : OnCube t c) : t c := by
  cases d
  cases c with
  | extensive =>
    have h0 := h.hit Example.intersection (by decide)
    have h1 := h.hit Example.zero (by decide)
    have h2 := h.hit Example.copy (by decide)
    simp at h0 h1 h2
    grind only
  | reductive =>
    have h0 := h.hit Example.implication (by decide)
    have h1 := h.hit Example.one (by decide)
    have h2 := h.hit Example.copy (by decide)
    simp at h0 h1 h2
    grind only
  | idem =>
    have h0 := h.hit Example.slowReduce (by decide)
    have h1 := h.hit Example.slowGrow (by decide)
    have h2 := h.hit Example.swap (by decide)
    simp at h0 h1 h2
    grind only
  | joinCompatible =>
    have h0 := h.hit Example.intersection (by decide)
    have h1 := h.hit Example.slowGrow (by decide)
    have h2 := h.hit Example.swap (by decide)
    simp at h0 h1 h2
    grind only
  | meetCompatible =>
    have h0 := h.hit Example.slowReduce (by decide)
    have h1 := h.hit Example.implication (by decide)
    have h2 := h.hit Example.swap (by decide)
    simp at h0 h1 h2
    grind only
  | preservesJoin =>
    have h0 := h.hit Example.intersection (by decide)
    have h1 := h.hit Example.joint (by decide)
    have h2 := h.hit Example.firstMeet (by decide)
    simp at h0 h1 h2
    grind only
  | preservesMeet =>
    have h0 := h.hit Example.choose (by decide)
    have h1 := h.hit Example.implication (by decide)
    have h2 := h.hit Example.firstJoin (by decide)
    simp at h0 h1 h2
    grind only
  | strict =>
    have h0 := h.hit Example.one (by decide)
    simp at h0
    grind only
  | total =>
    have h0 := h.hit Example.zero (by decide)
    simp at h0
    grind only

theorem complete : OnCube s c ↔ Entails s c := by
  constructor
  · intro h t d e
    exact d.reflect fun p m w => h p m fun i u => w i (e i u)
  intro h p m w
  exact h (Holds p) (sound m) w

theorem transfer {α : Type*} [BooleanAlgebra α] (h : OnCube s c) {p : α → α}
    (m : Monotone p) (w : ∀ i, s i → Holds p i) : Holds p c :=
  complete.mp h _ (sound m) w

end Hstar.Observation.Completion.TableLaws
