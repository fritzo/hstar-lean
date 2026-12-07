module

public import Hstar.Hereditary.CodeErasure
import Hstar.CombinatorEquations
import Hstar.Semi
import Hstar.GenericHeadTests

/-!
# Rejection by code casts with natural handlers

Erasure by natural handlers (`Hstar.Hereditary.CodeErasure`) turns rejection
into a SEMI question, as for Church polynomial types. Write
`E x = x o u` for one handler and `E x = SUBS (x o u) v` for two. Then
`E (CAST c x) = SEMI (E x)`. SEMI raises every input not below I to TOP,
and when the handlers are strict, `E y = TOP` forces `y = TOP` by
evaluation at BOT. So

* `E x <= I` or `CAST c x = TOP` (`IsHandler.reject_one`,
  `IsHandler.reject_two`);
* when the handlers also preserve TOP, every output is TOP, BOT, or erases
  to I (`IsHandler.trichotomy_one`, `IsHandler.trichotomy_two`).

The envelope form follows from a lower adjoint of each handler. If
`d o u <= I <= u o d`, then `x o u <= I` iff `x <= d`
(`comp_le_identity_iff`); with two handlers and adjoints `d` and `e`,
`SUBS (x o u) v <= I` iff `x <= env d e`, where
`env d e y1 y2 = d y1 | e y2` (`subs_le_identity_iff`). The identity is
its own adjoint, and `(K o u, d o CI TOP)` is an adjoint pair when
`(u, d)` is (`adjoint_k`). Both conditions are Horn premises
(`LESS COMP d u I`, `LESS I COMP u d`), so the rules

* `x <= d` or `CAST (h -> VAR) x = TOP`
  (`IsHandler.envelope_or_top_one`), and
* `x <= env d e` or `CAST (h -> h' -> VAR) x = TOP`
  (`IsHandler.envelope_or_top_two`)

need no relation beyond `IsHandler`. They give the BOOX rule
`x <= CI TOP` or `BOOX x = TOP`, and rederive the MAAYBE, SUUM and PROOD
envelope rules (`rawBoox_envelope_or_top_of_codes`, ...).
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open CodeCombinator

private theorem semi_raise_codes {y : Behavior} (hy : ¬ y ≤ Algebra.denote .identity) :
    app (codeCast (codeArr var var)) y = ⊤ := by
  rw [codeCast_semi, rawSemi_eq_semiCandidate]
  exact semiCandidate_raise hy

/-! ## Rejection in erasure form -/

/-- One strict natural handler: `x o u <= I` or `CAST (h -> VAR) x = TOP`. -/
theorem IsHandler.reject_one {h u : Behavior} (hu : IsHandler h u) (hs : app u ⊥ = ⊥)
    (x : Behavior) :
    Algebra.comp x u ≤ Algebra.denote .identity ∨
      app (codeCast (codeArr h var)) x = ⊤ := by
  by_cases hle : Algebra.comp x u ≤ Algebra.denote .identity
  · exact Or.inl hle
  · right
    have he := hu.erase_one var x
    rw [semi_raise_codes hle] at he
    apply eq_top_of_app_bot
    have hz := congrArg (fun g => app g ⊥) he
    simpa only [Observation.Behavior.comp_apply, hs, top_apply] using hz

/-- Two strict natural handlers: `SUBS (x o u) v <= I` or
`CAST (h -> h' -> VAR) x = TOP`. -/
theorem IsHandler.reject_two {h h' u v : Behavior} (hu : IsHandler h u) (hv : IsHandler h' v)
    (hs : app u ⊥ = ⊥) (hs' : app v ⊥ = ⊥) (x : Behavior) :
    app (app (Algebra.denote .s) (Algebra.comp x u)) v ≤ Algebra.denote .identity ∨
      app (codeCast (codeArr h (codeArr h' var))) x = ⊤ := by
  by_cases hle : app (app (Algebra.denote .s) (Algebra.comp x u)) v ≤ Algebra.denote .identity
  · exact Or.inl hle
  · right
    have he := hu.erase_two hv var x
    rw [semi_raise_codes hle] at he
    apply eq_top_of_app_bot
    apply eq_top_of_app_bot
    have hz := congrArg (fun g => app g ⊥) he
    simpa only [subs_apply, Observation.Behavior.comp_apply, hs, hs', top_apply] using hz

/-! ## Output trichotomy -/

private theorem semi_range_codes (y : Behavior) :
    app (codeCast (codeArr var var)) y = ⊥ ∨
      app (codeCast (codeArr var var)) y = Algebra.denote .identity ∨
      app (codeCast (codeArr var var)) y = ⊤ := by
  rw [codeCast_semi, rawSemi_eq_semiCandidate]
  exact semiCandidate_range y

/-- With one handler that is strict and preserves TOP, every output is TOP,
BOT, or erases to I. -/
theorem IsHandler.trichotomy_one {h u : Behavior} (hu : IsHandler h u) (hs : app u ⊥ = ⊥)
    (ht : app u ⊤ = ⊤) (x : Behavior) :
    app (codeCast (codeArr h var)) x = ⊤ ∨ app (codeCast (codeArr h var)) x = ⊥ ∨
      Algebra.comp (app (codeCast (codeArr h var)) x) u = Algebra.denote .identity := by
  have he := hu.erase_one var x
  rcases semi_range_codes (Algebra.comp x u) with hr | hr | hr
  · right; left
    rw [hr] at he
    have hz := congrArg (fun g => app g ⊤) he
    simp only [Observation.Behavior.comp_apply, ht, bot_apply] at hz
    exact (applyList_top_eq_bot_iff 1 _).mp hz
  · exact Or.inr (Or.inr (he.trans hr))
  · left
    rw [hr] at he
    apply eq_top_of_app_bot
    have hz := congrArg (fun g => app g ⊥) he
    simpa only [Observation.Behavior.comp_apply, hs, top_apply] using hz

/-- With two handlers that are strict and preserve TOP, every output is TOP,
BOT, or erases to I. -/
theorem IsHandler.trichotomy_two {h h' u v : Behavior} (hu : IsHandler h u)
    (hv : IsHandler h' v) (hs : app u ⊥ = ⊥) (hs' : app v ⊥ = ⊥) (ht : app u ⊤ = ⊤)
    (ht' : app v ⊤ = ⊤) (x : Behavior) :
    app (codeCast (codeArr h (codeArr h' var))) x = ⊤ ∨
      app (codeCast (codeArr h (codeArr h' var))) x = ⊥ ∨
      app (app (Algebra.denote .s)
        (Algebra.comp (app (codeCast (codeArr h (codeArr h' var))) x) u)) v =
        Algebra.denote .identity := by
  have he := hu.erase_two hv var x
  rcases semi_range_codes (app (app (Algebra.denote .s) (Algebra.comp x u)) v) with hr | hr | hr
  · right; left
    rw [hr] at he
    have hz := congrArg (fun g => app g ⊤) he
    simp only [subs_apply, Observation.Behavior.comp_apply, ht, ht', bot_apply] at hz
    exact (applyList_top_eq_bot_iff 2 _).mp hz
  · exact Or.inr (Or.inr (he.trans hr))
  · left
    rw [hr] at he
    apply eq_top_of_app_bot
    apply eq_top_of_app_bot
    have hz := congrArg (fun g => app g ⊥) he
    simpa only [subs_apply, Observation.Behavior.comp_apply, hs, hs', top_apply] using hz

/-! ## Envelopes from lower adjoints of handlers -/

/-- If `d o u <= I <= u o d`, then `x o u <= I` iff `x <= d`. -/
theorem comp_le_identity_iff {u d : Behavior}
    (hdu : Algebra.comp d u ≤ Algebra.denote .identity)
    (hud : Algebra.denote .identity ≤ Algebra.comp u d) (x : Behavior) :
    Algebra.comp x u ≤ Algebra.denote .identity ↔ x ≤ d := by
  have hdu' (z : Behavior) : app d (app u z) ≤ z := by
    simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using
      app_mono hdu (le_refl z)
  have hud' (y : Behavior) : y ≤ app u (app d y) := by
    simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using
      app_mono hud (le_refl y)
  constructor
  · intro h
    apply le_of_app_le
    intro y
    have hc := app_mono h (le_refl (app d y))
    rw [Observation.Behavior.comp_apply, Behavior.identity_apply] at hc
    exact (app_mono (le_refl x) (hud' y)).trans hc
  · intro h
    apply le_of_app_le
    intro z
    rw [Observation.Behavior.comp_apply, Behavior.identity_apply]
    exact (app_mono h (le_refl (app u z))).trans (hdu' z)

/-- `env d e = fun y1 y2 => d y1 | e y2`, written `COMP (CB e) (COMP J d)`. -/
def env (d e : Behavior) : Behavior :=
  Algebra.comp (app (app (Algebra.denote .c) (Algebra.denote .b)) e)
    (Algebra.comp (Algebra.denote .j) d)

theorem env_apply (d e y1 y2 : Behavior) :
    app (app (env d e) y1) y2 = app d y1 ⊔ app e y2 := by
  rw [env, Observation.Behavior.comp_apply, cb_app, Observation.Behavior.comp_apply,
    Observation.Behavior.comp_apply, j_apply]

/-- If `d o u <= I <= u o d` and `e o v <= I <= v o e`, then
`SUBS (x o u) v <= I` iff `x <= env d e`. -/
theorem subs_le_identity_iff {u v d e : Behavior}
    (hdu : Algebra.comp d u ≤ Algebra.denote .identity)
    (hud : Algebra.denote .identity ≤ Algebra.comp u d)
    (hev : Algebra.comp e v ≤ Algebra.denote .identity)
    (hve : Algebra.denote .identity ≤ Algebra.comp v e) (x : Behavior) :
    app (app (Algebra.denote .s) (Algebra.comp x u)) v ≤ Algebra.denote .identity ↔
      x ≤ env d e := by
  have hdu' (z : Behavior) : app d (app u z) ≤ z := by
    simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using
      app_mono hdu (le_refl z)
  have hud' (y : Behavior) : y ≤ app u (app d y) := by
    simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using
      app_mono hud (le_refl y)
  have hev' (z : Behavior) : app e (app v z) ≤ z := by
    simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using
      app_mono hev (le_refl z)
  have hve' (y : Behavior) : y ≤ app v (app e y) := by
    simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using
      app_mono hve (le_refl y)
  constructor
  · intro h
    apply le_of_app_le
    intro y1
    apply le_of_app_le
    intro y2
    rw [env_apply]
    have hc := app_mono h (le_refl (app d y1 ⊔ app e y2))
    rw [subs_apply, Observation.Behavior.comp_apply, Behavior.identity_apply] at hc
    refine (app_mono (app_mono (le_refl x) ?_) ?_).trans hc
    · exact (hud' y1).trans (app_mono (le_refl u) le_sup_left)
    · exact (hve' y2).trans (app_mono (le_refl v) le_sup_right)
  · intro h
    apply le_of_app_le
    intro z
    rw [subs_apply, Observation.Behavior.comp_apply, Behavior.identity_apply]
    refine (app_mono (app_mono h (le_refl (app u z))) (le_refl (app v z))).trans ?_
    rw [env_apply]
    exact sup_le (hdu' z) (hev' z)

/-- The identity is its own lower adjoint. -/
theorem adjoint_identity :
    Algebra.comp (Algebra.denote .identity : Behavior) (Algebra.denote .identity) ≤
        Algebra.denote .identity ∧
      (Algebra.denote .identity : Behavior) ≤
        Algebra.comp (Algebra.denote .identity) (Algebra.denote .identity) := by
  have h : Algebra.comp (Algebra.denote .identity : Behavior) (Algebra.denote .identity) =
      (Algebra.denote .identity : Behavior) := by
    apply ext
    intro z
    rw [Observation.Behavior.comp_apply, Behavior.identity_apply]
  rw [h]
  exact ⟨le_rfl, le_rfl⟩

/-- `(K o u, d o CI TOP)` is an adjoint pair when `(u, d)` is. -/
theorem adjoint_k {u d : Behavior} (hdu : Algebra.comp d u ≤ Algebra.denote .identity)
    (hud : Algebra.denote .identity ≤ Algebra.comp u d) :
    Algebra.comp (Algebra.comp d (box ⊤)) (Algebra.comp (Algebra.denote .k) u) ≤
        Algebra.denote .identity ∧
      Algebra.denote .identity ≤
        Algebra.comp (Algebra.comp (Algebra.denote .k) u) (Algebra.comp d (box ⊤)) := by
  constructor
  · apply le_of_app_le
    intro z
    simp only [Observation.Behavior.comp_apply, box_apply, k_apply]
    simpa only [Observation.Behavior.comp_apply] using app_mono hdu (le_refl z)
  · apply le_of_app_le
    intro y
    apply le_of_app_le
    intro w
    simp only [Observation.Behavior.comp_apply, box_apply, k_apply, Behavior.identity_apply]
    have h := app_mono hud (le_refl (app y ⊤))
    simp only [Observation.Behavior.comp_apply, Behavior.identity_apply] at h
    exact (app_mono (le_refl y) le_top).trans h

/-- `K o u` is strict when `u` is. -/
theorem comp_k_bot {u : Behavior} (hs : app u ⊥ = ⊥) :
    app (Algebra.comp (Algebra.denote .k) u) ⊥ = ⊥ := by
  rw [Observation.Behavior.comp_apply, hs, k_bot]

/-! ## Envelope rules -/

/-- One strict natural handler with a lower adjoint `d`:
`x <= d` or `CAST (h -> VAR) x = TOP`. -/
theorem IsHandler.envelope_or_top_one {h u d : Behavior} (hu : IsHandler h u)
    (hs : app u ⊥ = ⊥) (hdu : Algebra.comp d u ≤ Algebra.denote .identity)
    (hud : Algebra.denote .identity ≤ Algebra.comp u d) (x : Behavior) :
    x ≤ d ∨ app (codeCast (codeArr h var)) x = ⊤ := by
  rcases hu.reject_one hs x with h | h
  · exact Or.inl ((comp_le_identity_iff hdu hud x).mp h)
  · exact Or.inr h

/-- Two strict natural handlers with lower adjoints `d` and `e`:
`x <= env d e` or `CAST (h -> h' -> VAR) x = TOP`. -/
theorem IsHandler.envelope_or_top_two {h h' u v d e : Behavior} (hu : IsHandler h u)
    (hv : IsHandler h' v) (hs : app u ⊥ = ⊥) (hs' : app v ⊥ = ⊥)
    (hdu : Algebra.comp d u ≤ Algebra.denote .identity)
    (hud : Algebra.denote .identity ≤ Algebra.comp u d)
    (hev : Algebra.comp e v ≤ Algebra.denote .identity)
    (hve : Algebra.denote .identity ≤ Algebra.comp v e) (x : Behavior) :
    x ≤ env d e ∨ app (codeCast (codeArr h (codeArr h' var))) x = ⊤ := by
  rcases hu.reject_two hv hs hs' x with h | h
  · exact Or.inl ((subs_le_identity_iff hdu hud hev hve x).mp h)
  · exact Or.inr h

/-! ## Instances -/

private theorem k_adjoint :
    Algebra.comp (box ⊤) (Algebra.denote .k) ≤ Algebra.denote .identity ∧
      Algebra.denote .identity ≤ Algebra.comp (Algebra.denote .k) (box ⊤) := by
  have h := adjoint_k adjoint_identity.1 adjoint_identity.2
  have h1 : Algebra.comp (Algebra.denote .identity) (box ⊤) = box ⊤ := by
    apply ext; intro z; rw [Observation.Behavior.comp_apply, Behavior.identity_apply]
  have h2 : Algebra.comp (Algebra.denote .k) (Algebra.denote .identity) =
      (Algebra.denote .k : Behavior) := by
    apply ext; intro z; rw [Observation.Behavior.comp_apply, Behavior.identity_apply]
  rwa [h1, h2] at h

/-- `x <= CI TOP` or `BOOX x = TOP`. -/
theorem rawBoox_envelope_or_top_of_codes (x : Behavior) : x ≤ box ⊤ ∨ app rawBoox x = ⊤ := by
  have h := isHandler_k.envelope_or_top_one k_bot k_adjoint.1 k_adjoint.2 x
  rwa [codeCast_boox] at h

/-- `x o K <= I` or `BOOX x = TOP`, the BOOX rejection rule of `types.theory`. -/
theorem rawBoox_reject_of_codes (x : Behavior) :
    Algebra.comp x (Algebra.denote .k) ≤ Algebra.denote .identity ∨ app rawBoox x = ⊤ := by
  have h := isHandler_k.reject_one k_bot x
  rwa [codeCast_boox] at h

/-- `x <= K | INR TOP` or `MAAYBE x = TOP`. -/
theorem rawMaaybe_envelope_or_top_of_codes (x : Behavior) :
    x ≤ maaybeEnvelope ∨ app rawMaaybe x = ⊤ := by
  have he : env (Algebra.denote .identity) (box ⊤) = maaybeEnvelope := by
    apply ext; intro y1; apply ext; intro y2
    rw [env_apply, maaybeEnvelope_apply, Behavior.identity_apply, box_apply]
  have h := isHandler_var.envelope_or_top_two isHandler_k (Behavior.identity_apply ⊥) k_bot
    adjoint_identity.1 adjoint_identity.2 k_adjoint.1 k_adjoint.2 x
  rwa [codeCast_maaybe, he] at h

/-- `x <= INL TOP | INR TOP` or `SUUM x = TOP`. -/
theorem rawSuum_envelope_or_top_of_codes (x : Behavior) :
    x ≤ suumEnvelope ∨ app rawSuum x = ⊤ := by
  have he : env (box ⊤) (box ⊤) = suumEnvelope := by
    apply ext; intro y1; apply ext; intro y2
    rw [env_apply, suumEnvelope_apply, box_apply, box_apply]
  have h := isHandler_k.envelope_or_top_two isHandler_k k_bot k_bot
    k_adjoint.1 k_adjoint.2 k_adjoint.1 k_adjoint.2 x
  rwa [codeCast_suum, he] at h

/-- `x <= PAIR TOP TOP` or `PROOD x = TOP`. -/
theorem rawProod_envelope_or_top_of_codes (x : Behavior) :
    x ≤ proodEnvelope ∨ app rawProod x = ⊤ := by
  have ha := adjoint_k k_adjoint.1 k_adjoint.2
  have hd : Algebra.comp (box ⊤) (box ⊤) = proodEnvelope := by
    apply ext; intro y
    rw [Observation.Behavior.comp_apply, box_apply, box_apply, proodEnvelope_apply]
  rw [hd] at ha
  have h := (isHandler_k.arr any).envelope_or_top_one (comp_k_bot k_bot) ha.1 ha.2 x
  rwa [codeCast_prood] at h

end Hstar.Hereditary
