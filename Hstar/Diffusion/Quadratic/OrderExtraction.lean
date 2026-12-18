module

public import Hstar.Diffusion.Quadratic.HornCompiler

/-!
# Extracting erasure and rectangle proofs from partial tables

Positive and negative comparisons have separate evidence. Neither needs to
be complete. Function lookups and all decisions use only finite names.

-/

@[expose] public section
namespace Hstar.Diffusion.Quadratic

variable {A B X E I : Type}

section

variable [PartialOrder X] {f : X → X} {a b : X}

theorem constant_interval (hf : Monotone f) (h : f b ≤ f a)
    {x y : X} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f x = f y :=
  le_antisymm ((hf hx.2).trans (h.trans (hf hy.1))) ((hf hy.2).trans (h.trans (hf hx.1)))

theorem constant_iff_endpoints [BoundedOrder X] (hf : Monotone f) :
    (∀ x y, f x = f y) ↔ f Top.top ≤ f ⊥ :=
  ⟨fun h => (h _ _).le, fun h _ _ => constant_interval hf h
    ⟨bot_le, le_top⟩ ⟨bot_le, le_top⟩⟩

end

/-- A named interval. Degenerate intervals represent points, and one bound
can be an extremum to represent a principal cone. -/
structure Bounds (E : Type) where
  lo : E
  hi : E
  deriving DecidableEq, Repr

def Bounds.event [Preorder X] (val : E → X) (d : Bounds E) : Set X :=
  Set.Icc (val d.lo) (val d.hi)

structure OrderIndex (E : Type) where
  full : Bounds E
  le : E → E → Bool
  nle : E → E → Bool

namespace OrderIndex

variable (O : OrderIndex E)

structure Sound [Preorder X] (val : E → X) : Prop where
  all : ∀ x, x ∈ O.full.event val
  le : ∀ a b, O.le a b → val a ≤ val b
  nle : ∀ a b, O.nle a b → ¬ val a ≤ val b

/-- Two endpoint lookups and one comparison. A miss returns no certificate. -/
def constant (row : E → Option E) (d : Bounds E) : Bool :=
  match row d.lo, row d.hi with
  | some a, some b => O.le b a
  | _, _ => false

def separates (d : I → Bounds E) (i j : I) : Bool :=
  O.nle (d i).lo (d j).hi || O.nle (d j).lo (d i).hi

def domain (d : I → Bounds E) : Option I → Bounds E
  | none => O.full
  | some i => d i

/-- Only the lower and upper corners need to be evaluated. -/
def image (op : E → E → Option E) (d : I → Bounds E) (c : Rectangle I) : Option (Bounds E) :=
  let a := O.domain d c.left
  let b := O.domain d c.right
  match op a.lo b.lo, op a.hi b.hi with
  | some u, some v => some ⟨u,v⟩
  | _, _ => none

variable {O} [PartialOrder X] {val : E → X} (h : O.Sound val)

include h in
theorem constant_sound {row : E → Option E} {f : X → X} (hf : Monotone f)
    (hr : ∀ i j, row i = some j → val j = f (val i))
    {d : Bounds E} (hc : O.constant row d) :
    ∀ x ∈ d.event val, ∀ y ∈ d.event val, f x = f y := by
  unfold constant at hc
  split at hc
  · next a b ha hb =>
    have he := h.le _ _ hc
    rw [hr _ _ ha, hr _ _ hb] at he
    exact fun _ hx _ hy => constant_interval hf he hx hy
  · contradiction

include h in
theorem separates_sound (d : I → Bounds E) :
    Rectangle.Separates (fun i => (d i).event val) (O.separates d) := by
  intro i j hsep x hi hj
  rcases Bool.or_eq_true_iff.mp hsep with ha | hb
  · exact h.nle _ _ ha (hi.1.trans hj.2)
  · exact h.nle _ _ hb (hj.1.trans hi.2)

include h in
private theorem domain_sound (d : I → Bounds E) (j : Option I) (x : X)
    (hx : Rectangle.test (fun i => (d i).event val) j x) : x ∈ (O.domain d j).event val := by
  cases j with
  | none => exact h.all x
  | some => exact hx

include h in
theorem image_sound {op : E → E → Option E} {f : X → X → X}
    (hf : ∀ x y u v, x ≤ u → y ≤ v → f x y ≤ f u v)
    (hop : ∀ a b e, op a b = some e → val e = f (val a) (val b))
    (d : I → Bounds E) (c : Rectangle I) {out : Bounds E} (hc : O.image op d c = some out)
    (x y : X) (hxy : c.holds (fun j => (d j).event val) x y) : f x y ∈ out.event val := by
  have hx := domain_sound h d _ _ hxy.1
  have hy := domain_sound h d _ _ hxy.2
  simp only [image] at hc
  split at hc
  · next a b ha hb =>
    cases hc
    change val a ≤ f x y ∧ f x y ≤ val b
    rw [hop _ _ _ ha, hop _ _ _ hb]
    exact ⟨hf _ _ _ _ hx.1 hy.1, hf _ _ _ _ hx.2 hy.2⟩
  · contradiction

variable {M : Algebra A B X} (D : EGraph M E)

/-- Scan any list of left inputs for right-argument erasure. -/
def rows (O : OrderIndex E) (b : B) (es : List E) : List E :=
  es.filter fun e => O.constant (D.opE b e) O.full

/-- Scan any list of right inputs for left-argument erasure. -/
def columns (O : OrderIndex E) (b : B) (es : List E) : List E :=
  es.filter fun e => O.constant (fun a => D.opE b a e) O.full

theorem rows_sound (ho : O.Sound D.val) (b : B) (hf : ∀ x, Monotone (M.op b x))
    (es : List E) {e : E} (he : e ∈ rows D O b es) (y z : X) :
    M.op b (D.val e) y = M.op b (D.val e) z :=
  constant_sound ho (hf _) (D.opE_sound b e) (List.mem_filter.mp he).2 y (ho.all _) z (ho.all _)

theorem columns_sound (ho : O.Sound D.val) (b : B) (hf : ∀ y, Monotone fun x => M.op b x y)
    (es : List E) {e : E} (he : e ∈ columns D O b es) (x z : X) :
    M.op b x (D.val e) = M.op b z (D.val e) :=
  constant_sound ho (hf _) (fun a => D.opE_sound b a e) (List.mem_filter.mp he).2
    x (ho.all _) z (ho.all _)

end OrderIndex

end Hstar.Diffusion.Quadratic
