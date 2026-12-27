module

public import Hstar.PartialPolynomialTypes
-- Pomagma's generated obligations discover these lemmas through proof search.
public import Hstar.ClosureLaws -- shake: keep
public import Hstar.Pomagma.Binder -- shake: keep
public import Hstar.Hereditary.CodeRejection -- shake: keep
public import Hstar.CombinatorEquations -- shake: keep
public import Hstar.Divergence -- shake: keep
public import Hstar.TuringFixedPoint -- shake: keep
public import Hstar.FixedPointUniqueness -- shake: keep
public import Hstar.Pomagma.Types -- shake: keep
public import Hstar.Pomagma.CompletedExpr -- shake: keep
public import Hstar.A.Unit -- shake: keep
import Hstar.TypeConstructionExamples
import Hstar.CastComposition
import Hstar.Polynomial.Composition
import Hstar.Polynomial.HeadRepair
import Hstar.A.Join
import Hstar.Semi
import Hstar.AdjointPairs
import Hstar.Div
import Hstar.StrictPairCompleteness
import Hstar.ConjunctionBounds

/-!
# Named counterparts of Pomagma's reflection and cast rules

These statements use concrete contextual H* behaviors. SUBS is S, TRAN is
C, COMP is composition, and CI is `continuation`. The callback
`COMP (B T) f` is λr s. T (f r s), with one shared admissible pair.
Signatures below list slots in reverse handler-application order:
SEMI [0], BOOX [1], PROOD [2], BOOOL [0,0], MAAYBE [1,0], SUUM [1,1].
-/

@[expose] public section

namespace Hstar.PomagmaRules

open Observation (Behavior)
open Observation.Behavior

-- Join preservation in the first argument of the basic combinators.

theorem b_app_sup (f g : Behavior) :
    app (Algebra.denote .b) (f ⊔ g) =
      app (Algebra.denote .b) f ⊔ app (Algebra.denote .b) g := by
  apply ext
  intro x
  apply ext
  intro y
  rw [sup_app, sup_app]
  change app (Algebra.comp (f ⊔ g) x) y =
    app (Algebra.comp f x) y ⊔ app (Algebra.comp g x) y
  simp only [Observation.Behavior.comp_apply, sup_app]

theorem c_app_sup (f g : Behavior) :
    app (Algebra.denote .c) (f ⊔ g) =
      app (Algebra.denote .c) f ⊔ app (Algebra.denote .c) g := by
  apply ext
  intro x
  apply ext
  intro y
  simp only [sup_app, tran_apply]

theorem s_app_sup (f g : Behavior) :
    app (Algebra.denote .s) (f ⊔ g) =
      app (Algebra.denote .s) f ⊔ app (Algebra.denote .s) g := by
  apply ext
  intro x
  apply ext
  intro y
  simp only [sup_app, subs_apply]

theorem w_app_sup (f g : Behavior) :
    app (Algebra.denote .w) (f ⊔ g) =
      app (Algebra.denote .w) f ⊔ app (Algebra.denote .w) g := by
  apply ext
  intro x
  simp only [sup_app, copy_apply]

section

local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

theorem s_comp_k_sup (f : Behavior) :
    Algebra.comp S (K ⊔ f) = B ⊔ Algebra.comp S f := by
  apply ext
  intro x
  have hb : app S (app K x) = app B x := by
    apply ext
    intro g
    exact subs_k_left x g
  rw [Observation.Behavior.comp_apply, sup_app, s_app_sup, sup_app, Observation.Behavior.comp_apply]
  rw [hb]

theorem s_comp_sup_k (f : Behavior) :
    Algebra.comp S (f ⊔ K) = B ⊔ Algebra.comp S f := by
  rw [sup_comm f K, s_comp_k_sup]

theorem s_comp_s_sup_k :
    Algebra.comp S (S ⊔ K) = B ⊔ app (app (Algebra.denote .w) B) S := by
  rw [wb_app, s_comp_sup_k]

end

theorem app_bot_le_fixed (f : Behavior) :
    app f Bot.bot ≤ fixed f := by
  calc
    app f Bot.bot ≤ app f (fixed f) := app_mono le_rfl bot_le
    _ = fixed f := (fixed_unfold f).symm

-- A: order reflection, with precisely the source-rule hypotheses.

theorem top_le_of_top_le_app_bot (f : Behavior) (h : ⊤ ≤ app f ⊥) : ⊤ ≤ f := by
  apply Algebra.le_of_app_le
  intro x
  change app (⊤ : Behavior) x ≤ app f x
  rw [top_apply]
  exact h.trans (app_mono le_rfl _root_.bot_le)

/-- A behavior below its double BOT application is TOP or BOT. -/
theorem eq_top_or_le_bot_of_le_double_bot (x : Behavior)
    (hx : x ≤ app (app x Bot.bot) Bot.bot) : x = Top.top ∨ x ≤ Bot.bot := by
  by_cases htop : x = Top.top
  · exact Or.inl htop
  · right
    obtain ⟨n, hk⟩ := (ne_top_iff_killed x).mp htop
    induction n using Nat.twoStepInduction with
    | zero => exact hk.le
    | one =>
      change app x Bot.bot = Bot.bot at hk
      exact hx.trans_eq (by rw [hk, bot_apply])
    | more n ih _ =>
      change applyList (app (app x Bot.bot) Bot.bot) (List.replicate n Bot.bot) =
        Bot.bot at hk
      exact ih (((applyList_mono hx _).trans_eq hk).antisymm _root_.bot_le)

theorem le_bot_of_app_top_le_bot (f : Behavior) (h : app f ⊤ ≤ ⊥) : f ≤ ⊥ := by
  have he : app f ⊤ = ⊥ := h.antisymm _root_.bot_le
  have hb := (applyList_top_eq_bot_iff 1 f).mp he
  exact hb.le

theorem top_le_of_top_le_comp (f g : Behavior)
    (h : ⊤ ≤ Algebra.comp f g) (hg : app g ⊥ ≤ ⊥) : ⊤ ≤ f := by
  apply top_le_of_top_le_app_bot
  have hh := app_mono h (le_refl (⊥ : Behavior))
  rw [top_apply, Observation.Behavior.comp_apply] at hh
  exact hh.trans (app_mono le_rfl hg)

theorem le_bot_of_comp_le_bot (f g : Behavior)
    (h : Algebra.comp f g ≤ ⊥) (hg : ⊤ ≤ app g ⊤) : f ≤ ⊥ := by
  apply le_bot_of_app_top_le_bot
  have hh := app_mono h (le_refl (⊤ : Behavior))
  rw [bot_apply, Observation.Behavior.comp_apply] at hh
  exact (app_mono le_rfl hg).trans hh

theorem top_le_of_top_le_subs (f g : Behavior)
    (h : ⊤ ≤ app (app (Algebra.denote .s) f) g) (hg : app g ⊥ ≤ ⊥) : ⊤ ≤ f := by
  apply top_le_of_top_le_app_bot
  apply top_le_of_top_le_app_bot
  have hh := app_mono h (le_refl (⊥ : Behavior))
  rw [top_apply, subs_apply] at hh
  exact hh.trans (app_mono le_rfl hg)

theorem le_bot_of_subs_le_bot (f g : Behavior)
    (h : app (app (Algebra.denote .s) f) g ≤ ⊥) (hg : ⊤ ≤ app g ⊤) : f ≤ ⊥ := by
  apply le_bot_of_app_top_le_bot
  apply le_bot_of_app_top_le_bot
  have hh := app_mono h (le_refl (⊤ : Behavior))
  rw [bot_apply, subs_apply] at hh
  exact (app_mono le_rfl hg).trans hh

theorem top_le_of_top_le_tran_bot (f : Behavior)
    (h : ⊤ ≤ app (app (Algebra.denote .c) f) ⊥) : ⊤ ≤ f := by
  apply top_le_of_top_le_app_bot
  apply top_le_of_top_le_app_bot
  have hh := app_mono h (le_refl (⊥ : Behavior))
  simpa only [top_apply, tran_apply] using hh

theorem le_bot_of_tran_top_le_bot (f : Behavior)
    (h : app (app (Algebra.denote .c) f) ⊤ ≤ ⊥) : f ≤ ⊥ := by
  apply le_bot_of_app_top_le_bot
  apply le_bot_of_app_top_le_bot
  have hh := app_mono h (le_refl (⊤ : Behavior))
  simpa only [bot_apply, tran_apply] using hh

theorem top_le_of_top_le_w (f : Behavior)
    (h : ⊤ ≤ app (Algebra.denote .w) f) : ⊤ ≤ f := by
  apply top_le_of_top_le_app_bot
  apply top_le_of_top_le_app_bot
  have hh := app_mono h (le_refl (⊥ : Behavior))
  simpa only [top_apply, copy_apply] using hh

theorem le_bot_of_w_le_bot (f : Behavior)
    (h : app (Algebra.denote .w) f ≤ ⊥) : f ≤ ⊥ := by
  apply le_bot_of_app_top_le_bot
  apply le_bot_of_app_top_le_bot
  have hh := app_mono h (le_refl (⊤ : Behavior))
  simpa only [bot_apply, copy_apply] using hh

-- B: the explicit callback is λr s. T (f r s).

private theorem join_aBind (t : Behavior) (ht : PreservesJoin t) (f : Behavior) :
    app t (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) t) f) :=
  aBind_preservesJoin_comm f t _ ht (doublePost_apply t f)

theorem div_aBind (f : Behavior) :
    app div (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) div) f) :=
  join_aBind div div_preservesJoin f

theorem semi_aBind (f : Behavior) :
    app rawSemi (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) rawSemi) f) := by
  rw [rawSemi_eq_semiCandidate]
  exact join_aBind semiCandidate semiCandidate_preservesJoin f

theorem boool_aBind (f : Behavior) :
    app rawBoool (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) rawBoool) f) :=
  join_aBind rawBoool rawBoool_preservesJoin f

theorem boox_aBind (f : Behavior) :
    app rawBoox (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) rawBoox) f) :=
  join_aBind rawBoox rawBoox_preservesJoin f

theorem maaybe_aBind (f : Behavior) :
    app rawMaaybe (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) rawMaaybe) f) :=
  join_aBind rawMaaybe rawMaaybe_preservesJoin f

theorem suum_aBind (f : Behavior) :
    app rawSuum (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) rawSuum) f) :=
  join_aBind rawSuum rawSuum_preservesJoin f

theorem prood_aBind (f : Behavior) :
    app rawProod (app aConstructor f) =
      app aConstructor (Algebra.comp (app (Algebra.denote .b) rawProod) f) :=
  join_aBind rawProod rawProod_preservesJoin f

-- C: erasure expressed in the source combinators, and rejection disjunctions.

private theorem maaybeErase_eq_subs (f : Behavior) :
    maaybeErase f = app (app (Algebra.denote .s) f) (Algebra.denote .k) := by
  apply ext
  intro z
  rw [maaybeErase_apply, subs_apply]

private theorem suumErase_eq_comp (f : Behavior) :
    suumErase f = Algebra.comp (app (Algebra.denote .w) f) (Algebra.denote .k) := by
  apply ext
  intro z
  rw [suumErase_apply, Observation.Behavior.comp_apply, copy_apply]

private theorem proodErase_eq_comp (f : Behavior) :
    proodErase f = Algebra.comp f (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) := by
  apply ext
  intro z
  rw [proodErase_apply, Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]

theorem boool_erasure (x : Behavior) :
    app (Algebra.denote .w) (app rawBoool x) =
      app rawSemi (app (Algebra.denote .w) x) := by
  rw [rawSemi_eq_semiCandidate]
  exact booolErase_rawBoool x

theorem boox_erasure (x : Behavior) :
    Algebra.comp (app rawBoox x) (Algebra.denote .k) =
      app rawSemi (Algebra.comp x (Algebra.denote .k)) := by
  rw [rawSemi_eq_semiCandidate]
  exact booxErase_rawBoox x

theorem maaybe_erasure (x : Behavior) :
    app (app (Algebra.denote .s) (app rawMaaybe x)) (Algebra.denote .k) =
      app rawSemi (app (app (Algebra.denote .s) x) (Algebra.denote .k)) := by
  simpa only [maaybeErase_eq_subs, rawSemi_eq_semiCandidate] using maaybeErase_rawMaaybe x

theorem suum_erasure (x : Behavior) :
    Algebra.comp (app (Algebra.denote .w) (app rawSuum x)) (Algebra.denote .k) =
      app rawSemi (Algebra.comp (app (Algebra.denote .w) x) (Algebra.denote .k)) := by
  simpa only [suumErase_eq_comp, rawSemi_eq_semiCandidate] using suumErase_rawSuum x

theorem prood_erasure (x : Behavior) :
    Algebra.comp (app rawProod x) (Algebra.comp (Algebra.denote .k) (Algebra.denote .k)) =
      app rawSemi (Algebra.comp x (Algebra.comp (Algebra.denote .k) (Algebra.denote .k))) := by
  simpa only [proodErase_eq_comp, rawSemi_eq_semiCandidate] using proodErase_rawProod x

theorem maaybe_envelope_or_top (x : Behavior) :
    x ≤ Algebra.denote .k ⊔ inr ⊤ ∨ app rawMaaybe x = ⊤ := by
  by_cases h : x ≤ maaybeEnvelope
  · exact Or.inl h
  · exact Or.inr (rawMaaybe_raise_of_not_le_envelope h)

theorem suum_envelope_or_top (x : Behavior) :
    x ≤ inl ⊤ ⊔ inr ⊤ ∨ app rawSuum x = ⊤ := by
  by_cases h : x ≤ suumEnvelope
  · exact Or.inl h
  · exact Or.inr (rawSuum_raise_of_not_le_envelope h)

theorem prood_envelope_or_top (x : Behavior) :
    x ≤ Algebra.pair ⊤ ⊤ ∨ app rawProod x = ⊤ := by
  by_cases h : x ≤ proodEnvelope
  · exact Or.inl h
  · exact Or.inr (rawProod_raise_of_not_le_envelope h)

-- D: ground facts and DIV absorption.

theorem maaybe_bot : app rawMaaybe ⊥ = ⊥ := maaybeCast.bot

theorem maaybe_ci : app rawMaaybe continuation = inr ⊤ := rawMaaybe_continuation

/-- I is a left sum whose payload is the other handler; SUUM repairs that
handler-dependent payload to TOP. -/
theorem suum_i : app rawSuum (Algebra.denote .identity) = inl ⊤ := by
  let bs : BohmArgs 2 := .cons (.head 0 .nil) .nil
  have hs : (Bohm.head 1 bs).bindAll.denote Fin.elim0 = Algebra.denote .identity := by
    apply Polynomial.eq_of_applyList_fin 2
    intro env
    rw [Bohm.denote_bindAll, Bohm.denote_head_values]
    simp only [bs, BohmArgs.values, Bohm.denote_head_values, applyList,
      List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, Observation.Behavior.identity_apply]
    rfl
  have hp : app (Algebra.denote (Polynomial.payloadTerm (k := 0) suumArity 1 bs.elems)) ⊤ =
      inl ⊤ := by
    apply Polynomial.eq_of_applyList_fin 2
    intro env
    rw [Polynomial.payloadTerm_top]
    simp only [bs, BohmArgs.elems, List.map_cons, List.map_nil,
      Bohm.denote_head_values, BohmArgs.values, applyList,
      List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append, inl_apply]
    rfl
  have h := suumCast.head_round_eq 1 bs rfl
  rwa [hs, hp] at h

theorem nuum_inr (x : Behavior) : app nuumCast (inr x) = inr (app nuumCast x) :=
  nuumCast_inr_eq x

theorem maaybe_i : app rawMaaybe (Algebra.denote .identity) = ⊤ := by
  apply rawMaaybe_raise
  intro h
  have hh := app_mono h (le_refl (Algebra.denote .identity : Behavior))
  rw [maaybeErase_apply, Observation.Behavior.identity_apply,
    Observation.Behavior.identity_apply] at hh
  have ht := app_mono (app_mono hh (le_refl (⊥ : Behavior))) (le_refl (⊤ : Behavior))
  rw [k_apply, Observation.Behavior.identity_apply,
    Observation.Behavior.identity_apply, bot_apply] at ht
  exact _root_.top_ne_bot (ht.antisymm _root_.bot_le)

theorem nuum_i : app nuumCast (Algebra.denote .identity) = ⊤ := by
  have h := intersection_left rawMaaybe
    (Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) nuumCast))
    (Algebra.denote .identity)
  rw [← nuumCast_unfold] at h
  have hh := (app_mono (le_refl rawMaaybe)
    (nuumCast_extensive (Algebra.denote .identity))).trans h
  rw [maaybe_i] at hh
  exact _root_.le_top.antisymm hh

theorem nuum_inr_i : app nuumCast (inr (Algebra.denote .identity)) = inr ⊤ := by
  rw [nuum_inr, nuum_i]

private theorem inl_top_not_le_identity : ¬ inl ⊤ ≤ Algebra.denote .identity := by
  intro h
  have ht := app_mono (app_mono h (le_refl (Algebra.denote .identity : Behavior)))
    (le_refl (⊥ : Behavior))
  rw [inl_apply, Observation.Behavior.identity_apply,
    Observation.Behavior.identity_apply, Observation.Behavior.identity_apply] at ht
  exact _root_.top_ne_bot (ht.antisymm _root_.bot_le)

private theorem inr_top_not_le_inr_identity : ¬ inr ⊤ ≤ inr (Algebra.denote .identity) := by
  intro h
  have ht := app_mono
    (app_mono (app_mono h (le_refl (⊥ : Behavior)))
      (le_refl (Algebra.denote .identity : Behavior))) (le_refl (⊥ : Behavior))
  rw [inr_apply, inr_apply, Observation.Behavior.identity_apply,
    Observation.Behavior.identity_apply, top_apply, Observation.Behavior.identity_apply] at ht
  exact _root_.top_ne_bot (ht.antisymm _root_.bot_le)

theorem suum_not_le_semi : ¬ rawSuum ≤ rawSemi := by
  intro h
  have hh := app_mono h (le_refl (Algebra.denote .identity : Behavior))
  rw [suum_i, rawSemi_eq_semiCandidate, semiCandidate_identity] at hh
  exact inl_top_not_le_identity hh

theorem suum_not_le_unit : ¬ rawSuum ≤ unitCast := by
  intro h
  have hh := app_mono h (le_refl (Algebra.denote .identity : Behavior))
  rw [suum_i, unitCast_identity] at hh
  exact inl_top_not_le_identity hh

theorem nuum_not_le_maaybe : ¬ nuumCast ≤ rawMaaybe := by
  intro h
  have hh := app_mono h (le_refl (inr (Algebra.denote .identity)))
  rw [nuum_inr_i, (MaaybeNatural.some _).fixed] at hh
  exact inr_top_not_le_inr_identity hh

theorem nuum_not_le_maybe : ¬ nuumCast ≤ maybeCast := by
  intro h
  have hh := app_mono h (le_refl (inr (Algebra.denote .identity)))
  rw [nuum_inr_i, maybeCast_inr] at hh
  exact inr_top_not_le_inr_identity hh

theorem prood_a : app rawProod aConstructor = aConstructor := rawProod_aConstructor

/-- SEMI rejects every constant function with a nonbottom result. -/
theorem semi_comp_k : Algebra.comp rawSemi (Algebra.denote .k) = div := by
  rw [rawSemi_eq_semiCandidate]
  apply ext
  intro x
  rw [Behavior.comp_apply]
  by_cases hx : x = ⊥
  · rw [hx, k_bot, semiCandidate_bot, div_bot]
  rw [div_eq_top_of_ne_bot hx]
  rcases semiCandidate_range_rule (app (Algebra.denote .k) x) with h | h | h
  · exact h
  · have hk : app (Algebra.denote .k) x ≤ Algebra.denote .identity :=
      (semiCandidate_extensive _).trans_eq h
    have hxbot : x ≤ ⊥ := by
      simpa only [k_apply, Behavior.identity_apply] using app_mono hk (le_refl (⊥ : Behavior))
    exact (hx (le_antisymm hxbot bot_le)).elim
  · have hxbot : x = ⊥ := by
      simpa only [k_apply, bot_apply] using congrArg (fun f => app f (⊥ : Behavior)) h
    exact (hx hxbot).elim

/-- Evaluating a SEMI result at TOP detects every nonbottom input. -/
theorem tran_semi_top : app (app (Algebra.denote .c) rawSemi) (Top.top : Behavior) = div := by
  rw [rawSemi_eq_semiCandidate]
  apply ext
  intro x
  rw [tran_apply]
  by_cases hx : x = ⊥
  · rw [hx, semiCandidate_bot, bot_apply, div_bot]
  rw [div_eq_top_of_ne_bot hx]
  rcases semiCandidate_range_rule x with h | h | h
  · rw [h, top_apply]
  · rw [h, Behavior.identity_apply]
  · exact (hx h).elim

private theorem cb_ne_bot (x : Behavior) :
    app (app (Algebra.denote .c) (Algebra.denote .b)) x ≠ ⊥ := by
  intro h
  have ht := congrArg (fun f => app (app f (Top.top : Behavior)) (⊥ : Behavior)) h
  rw [tran_apply, b_eval, top_apply, bot_apply, bot_apply] at ht
  exact _root_.top_ne_bot ht

private theorem cb_le_identity_iff (x : Behavior) :
    app (app (Algebra.denote .c) (Algebra.denote .b)) x ≤ Algebra.denote .identity ↔
      x ≤ Algebra.denote .identity := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro y
    have hy := app_mono (app_mono h (le_refl (Algebra.denote .identity : Behavior))) (le_refl y)
    change app x y ≤ app (Algebra.denote .identity) y
    simpa only [tran_apply, b_eval, Behavior.identity_apply] using hy
  · intro h
    apply Algebra.le_of_app_le
    intro f
    apply Algebra.le_of_app_le
    intro y
    change app (app (app (app (Algebra.denote .c) (Algebra.denote .b)) x) f) y ≤
      app (app (Algebra.denote .identity) f) y
    rw [tran_apply, b_eval, Behavior.identity_apply]
    exact app_mono le_rfl ((app_mono h le_rfl).trans_eq (Behavior.identity_apply y))

private theorem semiCandidate_eq_identity {f : Behavior} (hf : f ≠ ⊥)
    (hle : f ≤ Algebra.denote .identity) : app semiCandidate f = Algebra.denote .identity := by
  rcases semiCandidate_range f with h | h | h
  · exact (hf (le_antisymm ((semiCandidate_extensive f).trans_eq h) _root_.bot_le)).elim
  · exact h
  · exact ((semiCandidate_eq_top_iff f).mp h hle).elim

/-- Self-composition under SEMI equals SEMI after precomposition with CB. -/
theorem subs_semi_wb :
    app (app (Algebra.denote .s) rawSemi) (app (Algebra.denote .w) (Algebra.denote .b)) =
      app (Algebra.denote .w)
        (Algebra.comp rawSemi (app (Algebra.denote .c) (Algebra.denote .b))) := by
  rw [rawSemi_eq_semiCandidate]
  apply ext
  intro x
  rw [subs_apply, copy_apply, copy_apply, Observation.Behavior.comp_apply]
  change app (app semiCandidate x) (Algebra.comp x x) =
    app (app semiCandidate (app (app (Algebra.denote .c) (Algebra.denote .b)) x)) x
  by_cases hle : x ≤ Algebra.denote .identity
  · have hcb : app (app (Algebra.denote .c) (Algebra.denote .b)) x ≤ Algebra.denote .identity :=
      (cb_le_identity_iff x).mpr hle
    rw [semiCandidate_eq_identity (cb_ne_bot x) hcb, Behavior.identity_apply]
    by_cases hx : x = ⊥
    · rw [hx, semiCandidate_bot, bot_apply]
    · rw [semiCandidate_eq_identity hx hle, Behavior.identity_apply,
        comp_self_of_le_identity x hle]
  · have hcb : ¬ app (app (Algebra.denote .c) (Algebra.denote .b)) x ≤ Algebra.denote .identity :=
      mt (cb_le_identity_iff x).mp hle
    rw [semiCandidate_raise hle, semiCandidate_raise hcb, top_apply, top_apply]

theorem div_comp_semi : Algebra.comp div rawSemi = div := by
  rw [rawSemi_eq_semiCandidate]
  exact TypeConstruction.IsClosure.div_comp closure_semiCandidate semiCandidate_bot

theorem div_comp_boool : Algebra.comp div rawBoool = div :=
  TypeConstruction.IsClosure.div_comp closure_rawBoool rawBoool_bot

theorem div_comp_bool : Algebra.comp div boolCast = div :=
  TypeConstruction.IsClosure.div_comp closure_boolCast boolCast_bot

theorem div_comp_boox : Algebra.comp div rawBoox = div :=
  TypeConstruction.IsClosure.div_comp closure_rawBoox rawBoox_bot

theorem div_comp_maaybe : Algebra.comp div rawMaaybe = div :=
  TypeConstruction.IsClosure.div_comp closure_rawMaaybe maaybeCast.bot

theorem div_comp_maybe : Algebra.comp div maybeCast = div :=
  TypeConstruction.IsClosure.div_comp closure_maybeCast maybeCast_bot

theorem div_comp_suum : Algebra.comp div rawSuum = div :=
  TypeConstruction.IsClosure.div_comp closure_rawSuum suumCast.bot

theorem div_comp_sum : Algebra.comp div sumCast = div :=
  TypeConstruction.IsClosure.div_comp closure_sumCast sumCast_bot

theorem div_comp_prood : Algebra.comp div rawProod = div :=
  TypeConstruction.IsClosure.div_comp closure_rawProod proodCast.bot

theorem div_comp_nuum : Algebra.comp div nuumCast = div :=
  TypeConstruction.IsClosure.div_comp closure_nuumCast nuumCast_bot

theorem div_comp_num : Algebra.comp div numCast = div :=
  TypeConstruction.IsClosure.div_comp closure_numCast numCast_bot

-- E: exact partial-signature bridges. Slot 0 is the last handler applied.

/-- One nullary slot, [0]. -/
def semiSignature : Polynomial.Partial.Signature 1 := fun _ => some 0

/-- One unary slot, [1]. -/
def booxSignature : Polynomial.Partial.Signature 1 := fun _ => some 1

/-- One binary slot, [2]. -/
def proodSignature : Polynomial.Partial.Signature 1 := fun i => some (proodArity i)

/-- Two nullary slots, [0,0], applied in order 1 then 0. -/
def booolSignature : Polynomial.Partial.Signature 2 := fun _ => some 0

/-- Slots [1,0]: slot 1 is NONE (K), slot 0 is SOME (INR). -/
def maaybeSignature : Polynomial.Partial.Signature 2 := fun i => some (maaybeArity i)

/-- Slots [1,1]: slot 1 is INL, slot 0 is INR. -/
def suumSignature : Polynomial.Partial.Signature 2 := fun i => some (suumArity i)

theorem semi_eq_partial : rawSemi = Polynomial.Partial.raw semiSignature := by
  symm
  unfold semiSignature
  rw [Polynomial.Partial.raw_total]
  exact TypeConstruction.Examples.polynomial_semi

theorem boox_eq_partial : rawBoox = Polynomial.Partial.raw booxSignature := by
  symm
  unfold booxSignature
  rw [Polynomial.Partial.raw_total]
  rfl

theorem prood_eq_partial : rawProod = Polynomial.Partial.raw proodSignature := by
  symm
  unfold proodSignature
  rw [Polynomial.Partial.raw_total]
  exact proodCast.raw_eq.symm

theorem boool_eq_partial : rawBoool = Polynomial.Partial.raw booolSignature := by
  symm
  unfold booolSignature
  rw [Polynomial.Partial.raw_total]
  exact booolCast.raw_eq.symm

theorem maaybe_eq_partial : rawMaaybe = Polynomial.Partial.raw maaybeSignature := by
  symm
  unfold maaybeSignature
  rw [Polynomial.Partial.raw_total]
  exact maaybeCast.raw_eq.symm

theorem suum_eq_partial : rawSuum = Polynomial.Partial.raw suumSignature := by
  symm
  unfold suumSignature
  rw [Polynomial.Partial.raw_total]
  exact suumCast.raw_eq.symm

theorem semi_comp_boox : Algebra.comp rawSemi rawBoox = div := by
  rw [semi_eq_partial, boox_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 1) = div
  exact Polynomial.Partial.raw_absent_eq_div 1

theorem boox_comp_semi : Algebra.comp rawBoox rawSemi = div := by
  rw [boox_eq_partial, semi_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 1) = div
  exact Polynomial.Partial.raw_absent_eq_div 1

theorem semi_comp_prood : Algebra.comp rawSemi rawProod = div := by
  rw [semi_eq_partial, prood_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 1) = div
  exact Polynomial.Partial.raw_absent_eq_div 1

theorem prood_comp_semi : Algebra.comp rawProod rawSemi = div := by
  rw [prood_eq_partial, semi_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 1) = div
  exact Polynomial.Partial.raw_absent_eq_div 1

theorem boox_comp_prood : Algebra.comp rawBoox rawProod = div := by
  rw [boox_eq_partial, prood_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 1) = div
  exact Polynomial.Partial.raw_absent_eq_div 1

theorem prood_comp_boox : Algebra.comp rawProod rawBoox = div := by
  rw [prood_eq_partial, boox_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 1) = div
  exact Polynomial.Partial.raw_absent_eq_div 1

theorem boool_comp_suum : Algebra.comp rawBoool rawSuum = div := by
  rw [boool_eq_partial, suum_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 2) = div
  exact Polynomial.Partial.raw_absent_eq_div 2

theorem suum_comp_boool : Algebra.comp rawSuum rawBoool = div := by
  rw [suum_eq_partial, boool_eq_partial, Polynomial.Partial.raw_comp_eq_meet]
  change Polynomial.Partial.raw (Polynomial.Partial.absent 2) = div
  exact Polynomial.Partial.raw_absent_eq_div 2

theorem boool_comp_maaybe_comm :
    Algebra.comp rawBoool rawMaaybe = Algebra.comp rawMaaybe rawBoool := by
  rw [boool_eq_partial, maaybe_eq_partial]
  exact Polynomial.Partial.raw_comp_comm _ _

theorem suum_comp_maaybe_comm :
    Algebra.comp rawSuum rawMaaybe = Algebra.comp rawMaaybe rawSuum := by
  rw [suum_eq_partial, maaybe_eq_partial]
  exact Polynomial.Partial.raw_comp_comm _ _

/-- BOOOL and MAAYBE share only slot 1, the nullary NONE/K constructor. -/
theorem boool_meet_maaybe :
    Polynomial.Partial.meet booolSignature maaybeSignature =
      Fin.cases none (Fin.cases (some 0) Fin.elim0) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

/-- SUUM and MAAYBE share only slot 0, the unary INR constructor. -/
theorem suum_meet_maaybe :
    Polynomial.Partial.meet suumSignature maaybeSignature =
      Fin.cases (some 1) (Fin.cases none Fin.elim0) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

-- F: unequal-handler-count shortcuts, proved separately from the false
-- generic different-count rule.

private theorem semi_comp_two {arity : Fin 2 → Nat} (cast : Polynomial.Cast arity)
    (hfirst : arity 1 = 0) : Algebra.comp rawSemi cast.raw = div := by
  rw [rawSemi_eq_semiCandidate]
  apply cast.comp_eq_div_of_rejects_constructors semiCandidate
    semiCandidate_bot semiCandidate_top
  intro v i xs hlen heval
  exact semiCandidate_raise
    (Polynomial.two_handler_constructor_not_le_identity arity hfirst v i xs hlen heval)

private theorem two_comp_one {a : Fin 2 → Nat} {b : Fin 1 → Nat}
    (ca : Polynomial.Cast a) (cb : Polynomial.Cast b)
    (hneq : ∀ i, a 1 ≠ b i + 1) : Algebra.comp ca.raw cb.raw = div := by
  apply cb.comp_eq_div_of_rejects_constructors ca.raw ca.bot ca.top
  intro v i xs hlen heval
  apply ca.rejects_invalid
  intro hv
  apply hneq i
  have he (h : Behavior) : app v h = applyList h xs := by
    simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.append_nil, applyList] using
      heval (fun _ => h)
  exact (Polynomial.valid_one_handler_at_two_handlers a v xs he hv).trans
    (congrArg (· + 1) hlen)

private theorem one_comp_two {a : Fin 1 → Nat} {b : Fin 2 → Nat}
    (ca : Polynomial.Cast a) (cb : Polynomial.Cast b)
    (hneq : ∀ i, b i ≠ a 0 + 1) : Algebra.comp ca.raw cb.raw = div := by
  apply cb.comp_eq_div_of_rejects_constructors ca.raw ca.bot ca.top
  intro v i xs hlen heval
  apply ca.rejects_invalid
  intro hv
  exact hneq i (hlen.symm.trans
    (Polynomial.valid_two_handlers_at_one_handler a v i xs heval hv))

theorem semi_comp_boool : Algebra.comp rawSemi rawBoool = div :=
  semi_comp_two booolCast rfl

theorem semi_comp_maaybe : Algebra.comp rawSemi rawMaaybe = div :=
  semi_comp_two maaybeCast rfl

theorem boool_comp_semi : Algebra.comp rawBoool rawSemi = div := by
  rw [← TypeConstruction.Examples.polynomial_semi]
  exact two_comp_one booolCast (Polynomial.cast (fun _ : Fin 1 => 0)) (fun _ => by decide)

theorem maaybe_comp_semi : Algebra.comp rawMaaybe rawSemi = div := by
  rw [← TypeConstruction.Examples.polynomial_semi]
  exact two_comp_one maaybeCast (Polynomial.cast (fun _ : Fin 1 => 0)) (fun _ => by decide)

theorem boool_comp_prood : Algebra.comp rawBoool rawProod = div :=
  two_comp_one booolCast proodCast (fun _ => by simp [proodArity])

theorem maaybe_comp_prood : Algebra.comp rawMaaybe rawProod = div :=
  two_comp_one maaybeCast proodCast (fun _ => by change (0 : Nat) ≠ 3; decide)

theorem suum_comp_prood : Algebra.comp rawSuum rawProod = div :=
  two_comp_one suumCast proodCast (fun _ => by simp [suumArity, proodArity])

theorem boox_comp_boool : Algebra.comp rawBoox rawBoool = div :=
  one_comp_two (Polynomial.cast booxArity) booolCast (fun _ => by decide)

theorem boox_comp_suum : Algebra.comp rawBoox rawSuum = div :=
  one_comp_two (Polynomial.cast booxArity) suumCast (fun _ => by simp [suumArity, booxArity])

theorem boox_comp_maaybe : Algebra.comp rawBoox rawMaaybe = div := by
  apply one_comp_two (Polynomial.cast booxArity) maaybeCast
  intro i
  exact Fin.cases (by decide) (Fin.cases (by decide) (fun k => Fin.elim0 k)) i

theorem boool_comp_boox : Algebra.comp rawBoool rawBoox = div :=
  two_comp_one booolCast (Polynomial.cast booxArity) (fun _ => by simp [booxArity])

theorem suum_comp_boox : Algebra.comp rawSuum rawBoox = div :=
  two_comp_one suumCast (Polynomial.cast booxArity) (fun _ => by simp [suumArity, booxArity])

theorem maaybe_comp_boox : Algebra.comp rawMaaybe rawBoox = div :=
  two_comp_one maaybeCast (Polynomial.cast booxArity) (fun _ => by change (0 : Nat) ≠ 2; decide)

theorem prood_comp_boool : Algebra.comp rawProod rawBoool = div :=
  one_comp_two proodCast booolCast (fun _ => by decide)

theorem prood_comp_suum : Algebra.comp rawProod rawSuum = div :=
  one_comp_two proodCast suumCast (fun _ => by simp [suumArity, proodArity])

theorem prood_comp_maaybe : Algebra.comp rawProod rawMaaybe = div := by
  apply one_comp_two proodCast maaybeCast
  intro i
  exact Fin.cases (by decide) (Fin.cases (by decide) (fun k => Fin.elim0 k)) i

end Hstar.PomagmaRules

namespace Hstar.Observation.Behavior

open Polynomial (ProgramHead HeadProgram)

local notation "TOP" => Top.top

/-! ## Constructor rounding and numeral fixed points -/

theorem rawBoox_subs_identity (g : Behavior) :
    app rawBoox (app (app (Algebra.denote .s) (Algebra.denote .identity)) g) =
      box (app g TOP) := by
  induction g using Quotient.inductionOn with | h g
  let payload : HeadExpr (Fin 1) := .app (.const g) (.var 0)
  let source : ProgramHead 1 0 := .unary 0 payload
  have he : (Algebra.denote source.term : Behavior) =
      app (app (Algebra.denote .s) (Algebra.denote .identity)) (ofCode g) := by
    apply Polynomial.eq_of_applyList_fin 1
    intro env
    rw [HeadProgram.apply]
    change app (env 0) (app (ofCode g) (env 0)) = _
    rw [show applyList _ (List.ofFn env).reverse = app _ (env 0) from rfl,
      subs_apply, identity_apply]
  apply ext
  intro f
  change app (app rawBoox (app (app (Algebra.denote .s) (Algebra.denote .identity)) (ofCode g))) f =
    app (box (app (ofCode g) TOP)) f
  rw [box_apply, ← he]
  exact (Polynomial.cast booxArity).round_unaryProgramHead (k := 0) 0 rfl payload (fun _ => f)

/-- The closed behavior of the forwarded BOOX source, λf x. f (p f x) x. -/
def forwardedBoxHead (p : Behavior) : Behavior :=
  let source : Expr (Fin 3) :=
    .app (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0))) (.var 0)
  app (Algebra.denote (Expr.closeFin source.bindFin.bindFin.bindFin)) p

theorem forwardedBoxHead_apply (p f x : Behavior) :
    app (app (forwardedBoxHead p) f) x = app (app f (app (app p f) x)) x := by
  simp only [forwardedBoxHead, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem rawBoox_forwarded (p : Behavior) :
    app rawBoox (forwardedBoxHead p) = box (app (app p TOP) TOP) := by
  induction p using Quotient.inductionOn with | h p
  let payload : HeadExpr (Fin 2) := .app (.app (.const p) (.var 1)) (.var 0)
  let source : ProgramHead 1 1 := .unary 0 payload
  have he : (Algebra.denote source.term : Behavior) = forwardedBoxHead (ofCode p) := by
    apply Polynomial.eq_of_applyList_fin 2
    intro env
    rw [HeadProgram.apply]
    change app (app (env 1) (app (app (ofCode p) (env 1)) (env 0))) (env 0) =
      app (app (forwardedBoxHead (ofCode p)) (env 1)) (env 0)
    rw [forwardedBoxHead_apply]
  apply ext
  intro f
  change app (app rawBoox (forwardedBoxHead (ofCode p))) f =
    app (box (app (app (ofCode p) TOP) TOP)) f
  rw [box_apply, ← he]
  exact (Polynomial.cast booxArity).round_unaryProgramHead (k := 1) 0 rfl payload (fun _ => f)

private theorem rawSuum_head (p e : Behavior) (i : Fin 2)
    (he : ∀ env : Fin 2 → Behavior,
      app (app e (env 1)) (env 0) = app (env i) (app (app p (env 1)) (env 0))) :
    ∀ env : Fin 2 → Behavior,
      app (app (app rawSuum e) (env 1)) (env 0) = app (env i) (app (app p TOP) TOP) := by
  induction p using Quotient.inductionOn with | h p
  let payload : HeadExpr (Fin 2) := .app (.app (.const p) (.var 1)) (.var 0)
  let source : ProgramHead 2 0 := .unary i payload
  have hs : (Algebra.denote source.term : Behavior) = e := by
    apply Polynomial.eq_of_applyList_fin 2
    intro env
    rw [HeadProgram.apply]
    exact (he env).symm
  intro env
  have h := suumCast.round_unaryProgramHead (k := 0) i rfl payload env
  change app (app (app rawSuum (Algebra.denote source.term)) (env 1)) (env 0) =
    app (env i) (app (app (ofCode p) TOP) TOP) at h
  rwa [hs] at h

/-- S B p is λf g. f (p f g). -/
theorem rawSuum_left_head (p : Behavior) :
    app rawSuum (app (app (Algebra.denote .s) (Algebra.denote .b)) p) =
      inl (app (app p TOP) TOP) := by
  apply Polynomial.eq_of_applyList_fin 2
  intro env
  change app (app _ (env 1)) (env 0) = app (app _ (env 1)) (env 0)
  rw [inl_apply]
  apply rawSuum_head p _ 1 ?_ env
  intro e
  rw [subs_apply]
  exact Algebra.b_apply _ _ _

/-- (S I) ∘ p is λf g. g (p f g). -/
theorem rawSuum_right_head (p : Behavior) :
    app rawSuum (Algebra.comp (app (Algebra.denote .s) (Algebra.denote .identity)) p) =
      inr (app (app p TOP) TOP) := by
  apply Polynomial.eq_of_applyList_fin 2
  intro env
  change app (app _ (env 1)) (env 0) = app (app _ (env 1)) (env 0)
  rw [inr_apply]
  apply rawSuum_head p _ 0 ?_ env
  intro e
  rw [comp_apply, subs_apply, identity_apply]

theorem box_app_top_le_rawBoox {g x : Behavior}
    (h : app (app (Algebra.denote .s) (Algebra.denote .identity)) g ≤ x) :
    box (app g TOP) ≤ app rawBoox x :=
  (rawBoox_subs_identity g).symm.le.trans (app_mono le_rfl h)

theorem rawBoox_w : app rawBoox (Algebra.denote .w) = box TOP := by
  have h : forwardedBoxHead falseSelector = Algebra.denote .w := by
    apply ext
    intro f
    apply ext
    intro x
    rw [forwardedBoxHead_apply, falseSelector_apply, copy_apply]
  rw [← h, rawBoox_forwarded, falseSelector_apply]

theorem rawSuum_wb : app rawSuum (app (Algebra.denote .w) (Algebra.denote .b)) = inl TOP := by
  have h : app (app (Algebra.denote .s) (Algebra.denote .b)) (Algebra.denote .identity) =
      app (Algebra.denote .w) (Algebra.denote .b) := by
    apply ext
    intro f
    rw [subs_apply, identity_apply, copy_apply]
  rw [← h, rawSuum_left_head, identity_apply, top_apply]

theorem rawSuum_ci : app rawSuum continuation = inr TOP := by
  have h : Algebra.comp (app (Algebra.denote .s) (Algebra.denote .identity)) (Algebra.denote .k) =
      continuation := by
    apply ext
    intro f
    apply ext
    intro g
    rw [comp_apply, subs_apply, identity_apply, k_apply, continuation_apply]
  rw [← h, rawSuum_right_head, k_apply]

theorem rawBoox_y : app rawBoox (Algebra.denote .leastFixedPoint) = box TOP := by
  let g : Behavior := box ⊥
  have hg : app g TOP = TOP := (box_apply _ _).trans (top_apply _)
  apply le_antisymm
  · rw [← rawBoox_box (TOP : Behavior)]
    apply app_mono le_rfl
    apply le_of_app_le
    intro f
    rw [leastFixedPoint_apply, box_apply, fixed_unfold f]
    exact app_mono le_rfl _root_.le_top
  · rw [← hg]
    apply box_app_top_le_rawBoox
    apply le_of_app_le
    intro f
    rw [subs_apply, identity_apply, box_apply, leastFixedPoint_apply]
    exact unfold_le_fixed f 2

private theorem num_inr_invariant_step (x : Behavior)
    (h : app numCast x = x ∧ app (app x ⊥) ⊥ = ⊥) :
    app numCast (inr x) = inr x ∧ app (app (inr x) ⊥) ⊥ = ⊥ :=
  ⟨numCast_inr_of_fixed h.1 h.2, (inr_apply _ _ _).trans (bot_apply _)⟩

private theorem num_inr_unfold_invariant (n : Nat) :
    let x := unfold (Algebra.denote .inr) n
    app numCast x = x ∧ app (app x ⊥) ⊥ = ⊥ := by
  induction n with
  | zero => exact ⟨numCast_bot, by simp only [unfold, bot_apply]⟩
  | succ n ih => exact num_inr_invariant_step _ ih

theorem fixed_numSucc_eq_fixed_inr : fixed numSucc = fixed (Algebra.denote .inr) := by
  symm
  apply fixed_eq_of_invariant _ _ (fun n => app numCast n = n ∧ app (app n ⊥) ⊥ = ⊥)
  · exact num_inr_unfold_invariant 0
  · exact num_inr_invariant_step
  · intro x hx
    exact (numSucc_eq_inr_of_fixed hx.1 hx.2).symm

theorem numCast_fixed_inr : app numCast (fixed (Algebra.denote .inr)) =
    fixed (Algebra.denote .inr) := by
  let f : Behavior := Algebra.denote .inr
  apply le_antisymm _ (numCast_extensive (fixed f))
  have hc : numCast = ofCode (.ofTerm .numCast) := denote_eq _
  rw [hc]
  change (Context.appRight (.ofTerm .numCast) .hole).act (fixed f) ≤ fixed f
  apply (fixed_context_le_iff_unfold f _ _).mpr
  intro n
  change app (ofCode (.ofTerm .numCast)) (unfold f n) ≤ fixed f
  rw [← hc, (num_inr_unfold_invariant n).1]
  exact unfold_le_fixed f n

theorem numCast_y_inr :
    app numCast (app (Algebra.denote .leastFixedPoint) (Algebra.denote .inr)) =
      app (Algebra.denote .leastFixedPoint) (Algebra.denote .inr) := by
  simpa only [leastFixedPoint_apply] using numCast_fixed_inr

theorem rawSuum_left_head_source (p : Behavior) :
    app rawSuum (app (app (Algebra.denote .s)
      (Algebra.comp (Algebra.denote .b) (Algebra.denote .identity))) p) =
      inl (app (app p TOP) TOP) := by
  rw [Algebra.comp_identity]
  exact rawSuum_left_head p

theorem rawBoox_forwarded_source (p : Behavior) :
    app rawBoox (Algebra.comp (Algebra.denote .w)
      (app (app (Algebra.denote .s) (Algebra.comp (Algebra.denote .b)
        (Algebra.denote .identity))) p)) = box (app (app p TOP) TOP) := by
  rw [Algebra.comp_identity]
  have he : Algebra.comp (Algebra.denote .w) (app (app (Algebra.denote .s)
      (Algebra.denote .b)) p) = forwardedBoxHead p := by
    apply ext
    intro f
    apply ext
    intro x
    simp only [comp_apply, copy_apply, subs_apply, b_eval, forwardedBoxHead_apply]
  rw [he]
  exact rawBoox_forwarded p

local notation "BOT" => (Bot.bot : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

private theorem b_probe (u : Behavior) :
    app (app B u) BOT = app K (app u BOT) := by
  apply Algebra.ext
  intro z
  change Algebra.app (Algebra.app (Algebra.app B u) BOT) z =
    Algebra.app (Algebra.app K (Algebra.app u BOT)) z
  rw [Algebra.b_apply, Algebra.k_apply]
  change app u (app BOT z) = app u BOT
  rw [bot_apply]

/-- Evaluating a closure under composition at BOT reduces to DIV. -/
theorem closure_b_probe (x : Behavior) :
    app (app (closure B) x) BOT = app div (app x BOT) := by
  apply le_antisymm
  · rcases div_range (app x BOT) with h | h
    · have hx : app x BOT = BOT :=
        (_root_.bot_le : BOT ≤ app x BOT).antisymm' ((le_div _).trans_eq h)
      have hB : app B div ≤ div := (le_div_iff_strict _).mpr (by
        rw [b_probe, div_bot, k_bot])
      have hu := closure_le B ((le_div_iff_strict _).mpr hx) hB
      exact ((app_mono hu le_rfl).trans_eq div_bot).trans_eq h.symm
    · exact _root_.le_top.trans_eq h.symm
  · exact closure_le K (app_mono (le_closure B x) le_rfl)
      ((b_probe _).symm.le.trans (app_mono (map_closure_le B x) le_rfl))

/-- Closure under any step above B raises a nonstrict input to TOP. -/
theorem closure_ge_b_eq_top (f x : Behavior) (hf : B ≤ f) (hx : ¬ app x BOT ≤ BOT) :
    app (closure f) x = TOP := by
  have hd : app div (app x BOT) = TOP := by
    rcases div_range (app x BOT) with h | h
    · exact (hx ((le_div _).trans_eq h)).elim
    · exact h
  have hb : TOP ≤ app (app (closure B) x) BOT := by rw [closure_b_probe, hd]
  have htop := PomagmaRules.top_le_of_top_le_app_bot _ hb
  have hclosure : app (closure B) x ≤ app (closure f) x :=
    closure_le B (le_closure f x)
      ((app_mono hf le_rfl).trans (map_closure_le f x))
  exact _root_.le_top.antisymm (htop.trans hclosure)

/-- The same input raises every intersection with a step above B to TOP. -/
theorem tran_intersection_ge_b_eq_top (f x : Behavior) (hf : B ≤ f) (hx : ¬ app x BOT ≤ BOT) :
    app (app (Algebra.denote .c) (app (Algebra.denote .intersection) f)) x = TOP := by
  apply Algebra.ext
  intro z
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c)
    (Algebra.app (Algebra.denote .intersection) f)) x) z = Algebra.app TOP z
  rw [Algebra.c_apply]
  change app (app (app (Algebra.denote .intersection) f) z) x = app TOP z
  rw [intersection_apply, intersection, top_apply]
  exact closure_ge_b_eq_top _ _ (hf.trans le_sup_left) hx

theorem closure_ge_b_eq_top_or_le_bot (f x : Behavior) (hf : B ≤ f) :
    app (closure f) x = TOP ∨ app x BOT ≤ BOT := by
  by_cases hx : app x BOT ≤ BOT
  · exact Or.inr hx
  · exact Or.inl (closure_ge_b_eq_top f x hf hx)

theorem tran_intersection_ge_b_eq_top_or_le_bot (f x : Behavior) (hf : B ≤ f) :
    app (app (Algebra.denote .c) (app (Algebra.denote .intersection) f)) x = TOP ∨
      app x BOT ≤ BOT := by
  by_cases hx : app x BOT ≤ BOT
  · exact Or.inr hx
  · exact Or.inl (tran_intersection_ge_b_eq_top f x hf hx)

end Hstar.Observation.Behavior
