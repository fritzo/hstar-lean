module

public import Hstar.Hereditary.CastInhabitants
import Hstar.A.Reduction

/-!
# Moving closure literals out of a cast

A cast type with closure literals acts on pairs functorially in two
independent pairs: the pair of the bound atom, and the pair `(c, c)` of
each literal. The pair `(r, s)` with every literal at `(c, c)` is the
composite of `(r, s)` with every literal at `(I, I)`, and of the identity
pair with every literal at `(c, c)`. So every instance factors
(`CastType.pairAt_factor`):

```text
ret t (r, s) = ret (erase t) (r, s) o ret t (I, I)
```

where `erase t` replaces every literal by `I`, and the payload map
`ret t (I, I)` maps each literal over its payload positions. A at a
generator whose instances all end with the same map `M` is A at the
remaining generator followed by `M` (`aConstructor_comp_right`). Hence A
at the generator of `t` is the code cast of `erase t` after the payload
map (`aConstructor_castTerm`):

```text
A (gen t) = codeRaw (erase t) o ret t (I, I)
```

For boxes this reads `A (boxOfGen c) = A (boxOfGen I) o ((c -> I) -> I)`
(`boxOf_payloadMap`): a box of `c` is a box of `any` whose payload is cast
by `c` on the way in. `A (boxOfGen I)` is the code cast of the box code
`(any -> a) -> a`.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-- If every instance of `g` is the instance of `h` followed by a fixed
map `M`, then A at `g` is A at `h` after `M`. -/
theorem aConstructor_comp_right {g h M : Behavior}
    (hg : ∀ r s, inst g r s = Algebra.comp (inst h r s) M) :
    app aConstructor g = Algebra.comp (app aConstructor h) M := by
  apply ext
  intro x
  rw [Behavior.comp_apply]
  apply le_antisymm
  · have hx := (aConstructor_head_le_iff g [x] (app (app aConstructor h) (app M x))).mpr
    simp only [applyList] at hx
    apply hx
    intro r s hrs
    rw [show app (app g r) s = _ from hg r s, Behavior.comp_apply]
    exact aBind_instance_le h [app M x] hrs
  · have hx := (aConstructor_head_le_iff h [app M x] (app (app aConstructor g) x)).mpr
    simp only [applyList] at hx
    apply hx
    intro r s hrs
    have h1 := aBind_instance_le g [x] hrs
    simp only [applyList] at h1
    rwa [show app (app g r) s = _ from hg r s, Behavior.comp_apply] at h1

namespace CastType

/-- Replace every literal by the identity. -/
def erase : CastType → CastType
  | .var => .var
  | .lit _ _ => .lit (Algebra.denote .identity) TypeConstruction.isClosure_identity
  | .arrow a b => .arrow (erase a) (erase b)

/-- The one-variable code of a cast type: literals become `any`. -/
def toCode : CastType → Code 1
  | .var => .atom (some 0)
  | .lit _ _ => .atom none
  | .arrow a b => .arrow (toCode a) (toCode b)

/-- Every instance factors through the payload map at the identity pair. -/
theorem pairAt_factor (t : CastType) (r s : Behavior) :
    (pairAt t r s).1 = Algebra.comp (pairAt t.erase r s).1
        (pairAt t (Algebra.denote .identity) (Algebra.denote .identity)).1 ∧
      (pairAt t r s).2 = Algebra.comp
        (pairAt t (Algebra.denote .identity) (Algebra.denote .identity)).2
        (pairAt t.erase r s).2 := by
  induction t with
  | var => exact ⟨(Algebra.comp_identity r).symm, (Algebra.identity_comp s).symm⟩
  | lit c hc => exact ⟨(Algebra.identity_comp c).symm, (Algebra.comp_identity c).symm⟩
  | arrow a b ha hb =>
    constructor
    · change _ = Algebra.comp (TypeConstruction.arrow _ _) (TypeConstruction.arrow _ _)
      rw [arrow_comp, ← ha.2, ← hb.1]
      rfl
    · change _ = Algebra.comp (TypeConstruction.arrow _ _) (TypeConstruction.arrow _ _)
      rw [arrow_comp, ← ha.1, ← hb.2]
      rfl

theorem castTerm_erase (t : CastType) : castTerm t.erase = codeTerm t.toCode := by
  induction t with
  | var => rfl
  | lit c hc => rfl
  | arrow a b ha hb => rw [erase, toCode, castTerm, codeTerm, ha, hb]

end CastType

/-- A at the generator of a cast type is the code cast of its erasure after
the payload map. -/
theorem aConstructor_castTerm (t : CastType) :
    app aConstructor (app CodeCombinator.codeGen (castTerm t)) =
      Algebra.comp (codeRaw t.toCode)
        (CastType.pairAt t (Algebra.denote .identity) (Algebra.denote .identity)).1 := by
  rw [← aConstructor_codeGen, ← CastType.castTerm_erase]
  apply aConstructor_comp_right
  intro r s
  rw [codeGen_castTerm, codeGen_castTerm]
  exact (CastType.pairAt_factor t r s).1

/-- A box of `c` is a box of `any` whose payload is cast by `c`. -/
theorem boxOf_payloadMap (c : Behavior) (hc : TypeConstruction.IsClosure c) :
    app aConstructor (boxOfGen c) =
      Algebra.comp (app aConstructor (boxOfGen (Algebra.denote .identity)))
        (TypeConstruction.arrow (TypeConstruction.arrow c (Algebra.denote .identity))
          (Algebra.denote .identity)) := by
  apply aConstructor_comp_right
  intro r s
  rw [boxOf_pairAt c hc, boxOf_pairAt _ TypeConstruction.isClosure_identity]
  exact (CastType.pairAt_factor (.arrow (.arrow (.lit c hc) .var) .var) r s).1

end Hstar.Hereditary
