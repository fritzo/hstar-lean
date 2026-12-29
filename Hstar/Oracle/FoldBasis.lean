module

public import Hstar.Oracle.DiscreteComprehension
public import Hstar.Oracle.ShallowArithmetic

/-! # A shallow calculus of generated data and folds

The rules mention a carrier formula, a guard, a seed, a constructor, an
enumerator and a fold. Arithmetic enters only in the interpretation. Two
instances of the same parameterized fold give the two binary operations.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Shallow.Basis

variable {U : Type} {domain : Option U} (b : Basis U domain)

/-- A program maps the carrier to itself. -/
def unaryOn (d f : U) := b.over d (b.dot d (b.dot f b.v0))

/-- A curried binary program is closed on the carrier. -/
def binaryOn (d f : U) := b.over d (b.over d (b.dot d (b.bin f b.v1 b.v0)))

/-- Apply a fold operator to its parameter-dependent seed and binary action. -/
def foldWith (r f h : U) := b.ap (b.ap r f) h

/-- The usual induction formula for an arbitrary zero set. -/
def inductOn (d z s : U) :=
  b.all (b.imp (b.mem (b.ap b.k z) b.v0)
    (b.imp (b.over d (b.imp (b.mem b.v0 b.v1) (b.mem (b.dot s b.v0) b.v1)))
      (b.over d (b.mem b.v0 b.v1))))

/-- Compare the box of each input with the enumeration. -/
def covers (g e : U) := b.le (b.ap g b.ci) (b.ap g (b.ap b.k e))

/-- The guard, formation and type rules for a fixed presentation.
All schematic clauses have at most two program variables. -/
structure FoldRules (V : U → Prop) (d g z s e r : U) : Prop extends b.Logic V where
  form_d : b.Form V d
  guard_in : ∀ p q, b.le (b.ap g p) (b.ap g q) →
    V (b.over d (b.atom (b.dot p b.hd) (b.dot q b.hd)))
  guard_out : ∀ p q, V (b.over d (b.atom (b.dot p b.hd) (b.dot q b.hd))) →
    b.le (b.ap g p) (b.ap g q)
  collect_of_unequal : ∀ φ, V (b.collect d b.unequal) → b.Form V φ → V (b.collect d φ)
  induction : b.covers g e → V (b.inductOn d z s)
  cancel : ∀ t, b.dot t s = b.i → V (b.over d (b.over d
    (b.imp (b.eq (b.dot s b.v1) (b.dot s b.v0)) (b.eq b.v1 b.v0))))
  separate : ∀ t, b.ap t z = b.bot → b.dot t s = b.ap b.k b.top →
    V (b.over d (b.neg (b.eq (b.dot s b.v0) (b.ap b.k z))))
  eq_refl : ∀ x, V (b.eq x x)
  weaken : ∀ φ, V φ → V (b.over d φ)
  identity : V (b.unaryOn d b.i)
  constant : ∀ x, V (b.dot d (b.ap b.k x)) → V (b.unaryOn d (b.ap b.k x))
  ignore : ∀ f, V (b.unaryOn d f) → V (b.binaryOn d (b.dot b.k f))
  fold : ∀ f h, b.covers g e → V (b.unaryOn d f) → V (b.binaryOn d h) →
    V (b.binaryOn d (b.foldWith r f h))
  fold_seed : ∀ f h, b.bin (b.foldWith r f h) b.v0 (b.ap b.k z) = b.dot f b.v0
  fold_next : ∀ f h, b.bin (b.foldWith r f h) b.v1 (b.dot s b.v0) =
    b.bin h (b.bin (b.foldWith r f h) b.v1 b.v0) b.v1
  drop : ∀ x y, b.sub (b.dot b.k x) y = x

/-- Ground certificates for a free generated algebra. The observers are a
left inverse and a discriminator for the constructor. -/
structure FreeData (V : U → Prop) (d g z s e back tag : U) : Prop where
  isolated : V (b.collect d b.unequal)
  seed : V (b.dot d (b.ap b.k z))
  next : V (b.unaryOn d s)
  covered : b.covers g e
  inverse : b.dot back s = b.i
  left_tag : b.ap tag z = b.bot
  right_tag : b.dot tag s = b.ap b.k b.top

/-- Interpret the arithmetic signature by two folds, ignoring the old
binary operations. The first action ignores its second argument. -/
def byFolds (r : U) : Basis U domain :=
  let a := b.foldWith r b.i (b.dot b.k b.inr)
  { b with add := a, mul := b.foldWith r (b.ap b.k b.zero) a }

section Interpretation

variable {b : Basis U domain} {V : U → Prop} {g z s e r d back tag : U}

theorem FoldRules.first (h : b.FoldRules V d g z s e r)
    (a : b.FreeData V d g z s e back tag) :
    V (b.binaryOn d (b.foldWith r b.i (b.dot b.k s))) :=
  h.fold _ _ a.covered h.identity (h.ignore s a.next)

theorem FoldRules.second (h : b.FoldRules V d g z s e r)
    (a : b.FreeData V d g z s e back tag) :
    V (b.binaryOn d (b.foldWith r (b.ap b.k z) (b.foldWith r b.i (b.dot b.k s)))) :=
  h.fold _ _ a.covered (h.constant _ a.seed) (h.first a)

variable (h : b.FoldRules V (b.isNum b.i) b.natGuard b.zero b.inr e r)
    (a : b.FreeData V (b.isNum b.i) b.natGuard b.zero b.inr e back tag)
include h a

/-- Recover the entire old interface by equations and forward implications.
No arithmetic equation or binary totality fact is a premise. -/
theorem FoldRules.closed : (b.byFolds r).Closed V := by
  have hd (x : U) : b.dot (b.isNum b.i) x = b.isNum x := by rw [b.isNum_dot, b.left]
  have ha (φ : U) : b.over (b.isNum b.i) φ = b.allN φ := by rw [over, hd]; rfl
  let f := b.foldWith r b.i (b.dot b.k b.inr)
  let m := b.foldWith r (b.ap b.k b.zero) f
  constructor
  · exact ⟨h.order_in, h.order_out, h.form_atom, h.form_imp, h.form_all, h.sub,
      h.mp, h.k_ax, h.s_ax, h.dne, h.gen, h.inst, h.vac, h.dist_all, h.leibniz⟩
  · cases domain with
    | none => trivial
    | some d =>
      have t := h.form_d
      change b.Form V (b.dot d b.i) at t
      rw [b.right] at t
      exact t
  · intro p q hp
    have t := h.guard_in p q hp
    rw [ha] at t
    exact t
  · intro p q hp
    apply h.guard_out
    rw [ha]
    exact hp
  · intro φ hf
    have t := h.collect_of_unequal φ a.isolated hf
    rw [collect, ha] at t
    exact t
  · have t := h.induction a.covered
    simp only [inductOn, ha] at t
    exact t
  · have t := a.seed
    rw [hd] at t
    exact t
  · have t := a.next
    rw [unaryOn, ha, hd] at t
    exact t
  · have t := h.first a
    rw [binaryOn, ha, ha, hd] at t
    exact t
  · have t := h.second a
    rw [binaryOn, ha, ha, hd] at t
    exact t
  · have t := h.separate tag a.left_tag a.right_tag
    rw [ha] at t
    exact t
  · have t := h.cancel back a.inverse
    rw [ha, ha] at t
    exact t
  · change V (b.allN (b.eq (b.bin f b.v0 (b.ap b.k b.zero)) b.v0))
    rw [← ha, show b.bin f b.v0 (b.ap b.k b.zero) = b.v0 from
      (h.fold_seed _ _).trans (b.left _)]
    exact h.weaken _ (h.eq_refl _)
  · change V (b.allN (b.allN (b.eq (b.bin f b.v1 (b.dot b.inr b.v0))
      (b.dot b.inr (b.bin f b.v1 b.v0)))))
    have eq : b.bin f b.v1 (b.dot b.inr b.v0) = b.dot b.inr (b.bin f b.v1 b.v0) := by
      rw [show b.bin f b.v1 (b.dot b.inr b.v0) =
        b.bin (b.dot b.k b.inr) (b.bin f b.v1 b.v0) b.v1 from h.fold_next _ _]
      unfold bin
      rw [b.assoc, h.drop]
    rw [← ha, ← ha, eq]
    exact h.weaken _ (h.weaken _ (h.eq_refl _))
  · change V (b.allN (b.eq (b.bin m b.v0 (b.ap b.k b.zero)) (b.ap b.k b.zero)))
    rw [← ha, show b.bin m b.v0 (b.ap b.k b.zero) = b.ap b.k b.zero from
      (h.fold_seed _ _).trans (b.constant _ _)]
    exact h.weaken _ (h.eq_refl _)
  · change V (b.allN (b.allN (b.eq (b.bin m b.v1 (b.dot b.inr b.v0))
      (b.bin f (b.bin m b.v1 b.v0) b.v1))))
    rw [← ha, ← ha, show b.bin m b.v1 (b.dot b.inr b.v0) =
      b.bin f (b.bin m b.v1 b.v0) b.v1 from h.fold_next _ _]
    exact h.weaken _ (h.weaken _ (h.eq_refl _))

theorem FoldRules.translation {q : Power.Pred []} (proof : Power.Deriv .full q) :
    V (Shallow.transPred (b.byFolds r) q) :=
  Power.shallow_translation (h.closed a) proof

theorem FoldRules.export_eq {x y : Power.Term [.num] .num}
    (proof : Power.Deriv .full (.all .num (.eq x y))) :
    b.le (b.ap b.natGuard (Shallow.prog (b.byFolds r) x))
      (b.ap b.natGuard (Shallow.prog (b.byFolds r) y)) ∧
    b.le (b.ap b.natGuard (Shallow.prog (b.byFolds r) y))
      (b.ap b.natGuard (Shallow.prog (b.byFolds r) x)) :=
  Power.shallow_export_eq (h.closed a) proof

end Interpretation
end Hstar.Observation.Completion.Shallow.Basis
