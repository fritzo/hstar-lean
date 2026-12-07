module

public import Hstar.Hereditary.CodeCasts
import Hstar.A.Reduction
import Hstar.CombinatorEquations

/-!
# Erasure of code casts by natural handlers

Naturality of a code cast fails for general typed terms
(`codeCast_naturality_counterexample`), but holds for erasure contexts.
A head context `E y = fun z => y (u1 z) ... (uk z)` commutes with A
whenever it commutes with every admissible instance
(`aConstructor_headContext`). For codes this holds when every handler
argument `u_i` commutes with sections: the section of the handler code `h_i`
at `(r, s)` sends `u_i z` to `u_i (s z)` (`IsHandler`). The identity is a
handler at `VAR`, every constant `K w` is a handler at `ANY`, and `K o u` is a
handler at `a -> h` whenever `u` is a handler at `h`, for every code `a`.
So constant handlers `K^n` serve every handler code that ends in `VAR`.

For one and two handlers, writing `CAST c = A (codeGen c)`:

* `IsHandler h u |- (CAST (h -> b) x) o u = CAST (a -> b) (x o u)`;
* `IsHandler h u, IsHandler h' v |-
  SUBS ((CAST (h -> h' -> b) x) o u) v = CAST (a -> b) (SUBS (x o u) v)`.

With `b = VAR` the right side is SEMI, which gives the erasure laws of all
Church polynomial types. All five erasure equations of `types.theory` are
rederived below (`rawBoool_erasure_of_codes`, `rawBoox_erasure_of_codes`,
`rawMaaybe_erasure_of_codes`, `rawSuum_erasure_of_codes`,
`rawProod_erasure_of_codes`). The handlers need not be constant: any `u`
with the section property works, and the handler codes may contain `any`
and `a` at either polarity. The first rule holds for every result code `b`.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open CodeCombinator

/-- A head context commutes with A when it commutes with every admissible
instance. Here `E y z = applyList y (U z)`. -/
theorem aConstructor_headContext {g g' x : Behavior} (E : Behavior → Behavior)
    (U : Behavior → List Behavior) (hE : ∀ y z, app (E y) z = applyList y (U z))
    (hg : ∀ r s, Algebra.Admissible r s → ∀ z,
      applyList (app (app (app g r) s) x) (U z) = app (app (app (app g' r) s) (E x)) z) :
    E (app (app aConstructor g) x) = app (app aConstructor g') (E x) := by
  apply ext
  intro z
  rw [hE]
  apply le_antisymm
  · change applyList (app aConstructor g) (x :: U z) ≤
      applyList (app aConstructor g') [E x, z]
    apply (aConstructor_head_le_iff g (x :: U z) _).mpr
    intro r s h
    change applyList (app (app (app g r) s) x) (U z) ≤ _
    rw [hg r s h z]
    exact aBind_instance_le g' [E x, z] h
  · change applyList (app aConstructor g') [E x, z] ≤
      applyList (app aConstructor g) (x :: U z)
    apply (aConstructor_head_le_iff g' [E x, z] _).mpr
    intro r s h
    change app (app (app (app g' r) s) (E x)) z ≤ _
    rw [← hg r s h z]
    exact aBind_instance_le g (x :: U z) h

/-! ## Code generators of arrows -/

theorem codeGen_arr (a b r s : Behavior) :
    app (app (app codeGen (codeArr a b)) r) s =
      TypeConstruction.arrow (app (app (app codeSec a) r) s) (app (app (app codeGen b) r) s) := by
  rw [codeGen_apply, arr_apply, pair_fst, codeSec_apply, codeGen_apply]

theorem codeSec_arr (a b r s : Behavior) :
    app (app (app codeSec (codeArr a b)) r) s =
      TypeConstruction.arrow (app (app (app codeGen a) r) s) (app (app (app codeSec b) r) s) := by
  rw [codeSec_apply, arr_apply, pair_snd, codeGen_apply, codeSec_apply]

theorem codeSec_var (r s : Behavior) : app (app (app codeSec var) r) s = s := by
  rw [codeSec_apply, var, Behavior.identity_apply, pair_snd]

theorem codeSec_any (r s : Behavior) :
    app (app (app codeSec any) r) s = Algebra.denote .identity := by
  rw [codeSec_apply, any, k_apply, pair_snd]

/-! ## Natural handlers -/

/-- `u` is a natural handler at the code `h`: the section of `h` at every
pair `(r, s)` sends `u z` to `u (s z)`. -/
def IsHandler (h u : Behavior) : Prop :=
  ∀ r s z, app (app (app (app codeSec h) r) s) (app u z) = app u (app s z)

/-- The identity is a handler at `VAR`. -/
theorem isHandler_var : IsHandler var (Algebra.denote .identity) := by
  intro r s z
  rw [codeSec_var, Behavior.identity_apply, Behavior.identity_apply]

/-- Every constant `K w` is a handler at `ANY`. -/
theorem isHandler_any (w : Behavior) : IsHandler any (app (Algebra.denote .k) w) := by
  intro r s z
  rw [codeSec_any, Behavior.identity_apply, k_apply, k_apply]

/-- `K o u` is a handler at `a -> h` when `u` is a handler at `h`. -/
theorem IsHandler.arr (a : Behavior) {h u : Behavior} (hu : IsHandler h u) :
    IsHandler (codeArr a h) (Algebra.comp (Algebra.denote .k) u) := by
  intro r s z
  rw [codeSec_arr, Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
  apply ext
  intro y
  rw [TypeConstruction.arrow_apply, k_apply, k_apply, hu]

/-- `K` is a handler at `ANY -> VAR`. -/
theorem isHandler_k : IsHandler (codeArr any var) (Algebra.denote .k) := by
  have h := isHandler_var.arr any
  intro r s z
  have hz := h r s z
  rwa [Observation.Behavior.comp_apply, Behavior.identity_apply,
    Observation.Behavior.comp_apply, Behavior.identity_apply] at hz

/-! ## Erasure laws -/

/-- One handler: `(CAST (h -> b) x) o u = CAST (VAR -> b) (x o u)`. -/
theorem IsHandler.erase_one {h u : Behavior} (hu : IsHandler h u) (b x : Behavior) :
    Algebra.comp (app (codeCast (codeArr h b)) x) u =
      app (codeCast (codeArr var b)) (Algebra.comp x u) := by
  refine aConstructor_headContext (fun y => Algebra.comp y u) (fun z => [app u z])
    (fun y z => Observation.Behavior.comp_apply y u z) (fun r s _ z => ?_)
  change app (app (app (app (app codeGen (codeArr h b)) r) s) x) (app u z) =
    app (app (app (app (app codeGen (codeArr var b)) r) s) (Algebra.comp x u)) z
  rw [codeGen_arr, codeGen_arr, TypeConstruction.arrow_apply, TypeConstruction.arrow_apply,
    codeSec_var, hu, Observation.Behavior.comp_apply]

/-- Two handlers: `SUBS ((CAST (h -> h' -> b) x) o u) v =
CAST (VAR -> b) (SUBS (x o u) v)`. -/
theorem IsHandler.erase_two {h h' u v : Behavior} (hu : IsHandler h u) (hv : IsHandler h' v)
    (b x : Behavior) :
    app (app (Algebra.denote .s) (Algebra.comp (app (codeCast (codeArr h (codeArr h' b))) x) u))
        v =
      app (codeCast (codeArr var b))
        (app (app (Algebra.denote .s) (Algebra.comp x u)) v) := by
  refine aConstructor_headContext
    (fun y => app (app (Algebra.denote .s) (Algebra.comp y u)) v) (fun z => [app u z, app v z])
    (fun y z => by rw [subs_apply, Observation.Behavior.comp_apply]; rfl) (fun r s _ z => ?_)
  change app (app (app (app (app (app codeGen (codeArr h (codeArr h' b))) r) s) x) (app u z))
      (app v z) =
    app (app (app (app (app codeGen (codeArr var b)) r) s)
      (app (app (Algebra.denote .s) (Algebra.comp x u)) v)) z
  rw [codeGen_arr, codeGen_arr, TypeConstruction.arrow_apply, codeGen_arr,
    TypeConstruction.arrow_apply, TypeConstruction.arrow_apply, codeSec_var, hu, hv,
    subs_apply, Observation.Behavior.comp_apply]

/-! ## Rederiving the polynomial erasure laws -/

/-- `(W (SUUM x)) o K = SEMI ((W x) o K)`, from two `K` handlers at `ANY -> VAR`. -/
theorem rawSuum_erasure_of_codes (x : Behavior) :
    Algebra.comp (app (Algebra.denote .w) (app rawSuum x)) (Algebra.denote .k) =
      app rawSemi (Algebra.comp (app (Algebra.denote .w) x) (Algebra.denote .k)) := by
  have hK := isHandler_k
  have hS (y : Behavior) : app (app (Algebra.denote .s) (Algebra.comp y (Algebra.denote .k)))
      (Algebra.denote .k) =
      Algebra.comp (app (Algebra.denote .w) y) (Algebra.denote .k) := by
    apply ext
    intro z
    rw [subs_apply, Observation.Behavior.comp_apply, Observation.Behavior.comp_apply, copy_apply]
  have h := hK.erase_two hK var x
  rw [codeCast_suum, codeCast_semi, hS, hS] at h
  exact h

/-- `(PROOD x) o (K o K) = SEMI (x o (K o K))`, from one handler at
`ANY -> ANY -> VAR`. -/
theorem rawProod_erasure_of_codes (x : Behavior) :
    Algebra.comp (app rawProod x) (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) =
      app rawSemi (Algebra.comp x (Algebra.comp (Algebra.denote .k) (Algebra.denote .k))) := by
  have hK := isHandler_k
  have h := (hK.arr any).erase_one var x
  rw [codeCast_prood, codeCast_semi] at h
  exact h

private theorem comp_identity (y : Behavior) : Algebra.comp y (Algebra.denote .identity) = y := by
  apply ext
  intro z
  rw [Observation.Behavior.comp_apply, Behavior.identity_apply]

/-- `W (BOOOL x) = SEMI (W x)`, from two identity handlers at `VAR`. -/
theorem rawBoool_erasure_of_codes (x : Behavior) :
    app (Algebra.denote .w) (app rawBoool x) = app rawSemi (app (Algebra.denote .w) x) := by
  have hW (y : Behavior) : app (app (Algebra.denote .s) (Algebra.comp y (Algebra.denote .identity)))
      (Algebra.denote .identity) = app (Algebra.denote .w) y := by
    apply ext
    intro z
    rw [subs_apply, Observation.Behavior.comp_apply, copy_apply, Behavior.identity_apply]
  have h := isHandler_var.erase_two isHandler_var var x
  rw [codeCast_boool, codeCast_semi, hW, hW] at h
  exact h

/-- `SUBS (MAAYBE x) K = SEMI (SUBS x K)`, from handlers `I` at `VAR` and `K`
at `ANY -> VAR`. -/
theorem rawMaaybe_erasure_of_codes (x : Behavior) :
    app (app (Algebra.denote .s) (app rawMaaybe x)) (Algebra.denote .k) =
      app rawSemi (app (app (Algebra.denote .s) x) (Algebra.denote .k)) := by
  have h := isHandler_var.erase_two isHandler_k var x
  rw [codeCast_maaybe, codeCast_semi, comp_identity, comp_identity] at h
  exact h

/-- `(BOOX x) o K = SEMI (x o K)`, from the handler `K` at `ANY -> VAR`. -/
theorem rawBoox_erasure_of_codes (x : Behavior) :
    Algebra.comp (app rawBoox x) (Algebra.denote .k) =
      app rawSemi (Algebra.comp x (Algebra.denote .k)) := by
  have h := isHandler_k.erase_one var x
  rw [codeCast_boox, codeCast_semi] at h
  exact h

end Hstar.Hereditary
