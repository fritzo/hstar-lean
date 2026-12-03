module

public import Hstar.Hereditary.Codes
import Hstar.A.ClosureCriteria
import Hstar.ExactDensity
import Hstar.AdjointPairs
import Hstar.Hereditary.PrenexCoverage

/-!
# Closure criteria for code casts

Three results reduce closure of a code cast to statements about finite
sources.

* A finite typed readback gives closure, preservation of binary joins and
  the description of fixed points by typed covers. The same argument proves
  join preservation for every prenex cast, where the readback is known.
* Density attainment: for each finite source, a behavior of a pair which is
  attained by admissible assignments at exact generated pairs and which
  bounds the cast at the pair `(BOT, TOP)`. This generalizes finite
  attainment by one assignment.
* A counterexample: for the payload code `(any -> a) -> a` and the source
  `fun h => h h`, no single admissible assignment attains the cast. So the
  finite-attainment criterion used for prenex casts does not extend to codes
  with payload atoms.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)

/-! ## Finite approximation of an arbitrary behavior's argument -/

theorem exists_bohm_of_app_ne_bot (G x : Behavior) (h : app G x ≠ ⊥) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ x ∧ app G (b.denote Fin.elim0) ≠ ⊥ := by
  induction G using Quotient.inductionOn with | h g
  let c : Observation.Context := .appRight g .hole
  have hc (y : Behavior) : c.act y = app (ofCode g) y := rfl
  obtain ⟨b, hb, hn⟩ := c.bohm_ne_bot (show c.act x ≠ ⊥ by rwa [hc])
  exact ⟨b, hb, by rwa [hc] at hn⟩

/-! ## A fixed class closed under joins -/

/-- If every finite output lies in a join-closed class of fixed points, the
cast is a closure and preserves binary joins. -/
theorem isClosure_preservesJoin_of_finite_fixed (R : Behavior) (Fixed : Behavior → Prop)
    (hext : ∀ x, x ≤ app R x) (hfix : ∀ x, Fixed x → app R x = x)
    (hjoin : ∀ x y, Fixed x → Fixed y → Fixed (x ⊔ y))
    (hfin : ∀ b : Bohm 0, Fixed (app R (b.denote Fin.elim0))) :
    TypeConstruction.IsClosure R ∧ PreservesJoin R := by
  refine ⟨TypeConstruction.isClosure_of_finite_idempotent R hext
    (fun b => (hfix _ (hfin b)).le), ?_⟩
  intro x y
  apply le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  refine (app_mono le_rfl (sup_le_sup (hext x) (hext y))).trans ?_
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨k, hk⟩ := c.represent
  let joinWith (w : Behavior) : Behavior := app (Algebra.denote .j) w
  have hjw (w u : Behavior) : app (joinWith w) u = w ⊔ u := Algebra.j_apply w u
  let G (w : Behavior) := Algebra.comp k (Algebra.comp R (Algebra.comp (joinWith (app R w)) R))
  have hG (w u : Behavior) : app (G w) u = c.act (app R (app R w ⊔ app R u)) := by
    simp only [G, Behavior.comp_apply, hjw, hk]
  have h1 : app (G y) x ≠ ⊥ := by rwa [hG, sup_comm]
  obtain ⟨b1, hb1, h1⟩ := exists_bohm_of_app_ne_bot (G y) x h1
  have h2 : app (G (b1.denote Fin.elim0)) y ≠ ⊥ := by rwa [hG, sup_comm, ← hG]
  obtain ⟨b2, hb2, h2⟩ := exists_bohm_of_app_ne_bot _ y h2
  rw [hG, hfix _ (hjoin _ _ (hfin b1) (hfin b2))] at h2
  intro hz
  apply h2
  apply le_antisymm ?_ _root_.bot_le
  exact (c.act_mono (sup_le_sup (app_mono le_rfl hb1) (app_mono le_rfl hb2))).trans_eq hz

/-! ## Prenex casts preserve joins -/

/-- Every prenex cast preserves binary joins. -/
theorem prenexRaw_preservesJoin {n : Nat} (t : ProbeType (Fin n)) : PreservesJoin (prenexRaw t) := by
  refine (isClosure_preservesJoin_of_finite_fixed (prenexRaw t)
    (fun x => ∃ u : LambdaKappa 0, u.HasType Fin.elim0 t ∧ x = u.denote Fin.elim0)
    (prenexRaw_extensive t) ?_ ?_ ?_).2
  · rintro x ⟨u, hu, rfl⟩
    exact prenexRaw_fixes_typed hu
  · rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨.join u v, .join hu hv, (LambdaKappa.denote_join _ _ _).symm⟩
  · intro b
    exact ⟨prenexRepair t b, prenexRepair_typed t b, prenexRaw_finite_eq_repair t b⟩

/-- Every one-atom hereditary cast preserves binary joins. -/
theorem raw_preservesJoin (t : TypeCode) : PreservesJoin (raw t) := by
  have h := prenexRaw_preservesJoin (mapAtoms (fun _ => (0 : Fin 1)) t)
  rwa [← codeRaw_ofPrenex, show mapAtoms some (mapAtoms (fun _ => (0 : Fin 1)) t) =
    mapAtoms (fun _ => some (0 : Fin 1)) t from mapAtoms_mapAtoms _ _ t, codeRaw_ofHereditary] at h

/-! ## Readback criterion for codes -/

/-- Every finite program-context observation of `f` is retained by one
finite code-typed term below `f`. -/
def CodeTypedCover {n : Nat} (a : Code n) (f : Behavior) : Prop :=
  ∀ c : Observation.Context, c.act f ≠ ⊥ → ∃ u : LambdaKappa 0,
    CodeTyped Fin.elim0 u a ∧ u.denote Fin.elim0 ≤ f ∧ c.act (u.denote Fin.elim0) ≠ ⊥

/-- Finite typed readback for a code. -/
def CodeReadback {n : Nat} (a : Code n) : Prop :=
  ∀ b : Bohm 0, ∃ u : LambdaKappa 0, CodeTyped Fin.elim0 u a ∧
    app (codeRaw a) (b.denote Fin.elim0) = u.denote Fin.elim0

private theorem act_codeRaw {n : Nat} (a : Code n) (c : Observation.Context) (x : Behavior) :
    (c.compose (.appRight (.ofTerm (codeRawTerm a)) .hole)).act x = c.act (app (codeRaw a) x) := by
  rw [Observation.Context.act_compose]
  change c.act (app (ofCode (.ofTerm (codeRawTerm a))) x) = _
  rw [← denote_eq, codeRaw_def]

theorem codeRaw_fixes_of_typedCover {n : Nat} {a : Code n} {f : Behavior}
    (hf : CodeTypedCover a f) : app (codeRaw a) f = f := by
  apply le_antisymm ?_ (codeRaw_extensive a f)
  apply le_of_context_ne_bot
  intro c hc
  let d : Observation.Context := c.compose (.appRight (.ofTerm (codeRawTerm a)) .hole)
  have hn : d.act f ≠ ⊥ := by rwa [act_codeRaw]
  obtain ⟨u, hu, huf, hobs⟩ := hf d hn
  rw [act_codeRaw, codeRaw_fixes_typed hu] at hobs
  intro hz
  exact hobs (((c.act_mono huf).trans_eq hz).antisymm _root_.bot_le)

/-- A finite typed readback for a code gives closure, preservation of
binary joins, typed coverage of every output, and the description of the
fixed points as the typed-covered behaviors. -/
theorem codeRaw_of_readback {n : Nat} {a : Code n} (h : CodeReadback a) :
    TypeConstruction.IsClosure (codeRaw a) ∧ PreservesJoin (codeRaw a) ∧
      (∀ f, CodeTypedCover a (app (codeRaw a) f)) ∧
      (∀ f, app (codeRaw a) f = f ↔ CodeTypedCover a f) := by
  have hcover (f : Behavior) : CodeTypedCover a (app (codeRaw a) f) := by
    intro c hc
    let d : Observation.Context := c.compose (.appRight (.ofTerm (codeRawTerm a)) .hole)
    obtain ⟨b, hb, ho⟩ := d.bohm_ne_bot (show d.act f ≠ ⊥ by rwa [act_codeRaw])
    obtain ⟨u, hu, he⟩ := h b
    rw [act_codeRaw, he] at ho
    exact ⟨u, hu, he ▸ app_mono le_rfl hb, ho⟩
  obtain ⟨hc, hj⟩ := isClosure_preservesJoin_of_finite_fixed (codeRaw a)
    (fun x => ∃ u : LambdaKappa 0, CodeTyped Fin.elim0 u a ∧ x = u.denote Fin.elim0)
    (codeRaw_extensive a)
    (by rintro x ⟨u, hu, rfl⟩; exact codeRaw_fixes_typed hu)
    (by
      rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨.join u v, .join hu hv, (LambdaKappa.denote_join _ _ _).symm⟩)
    (fun b => by obtain ⟨u, hu, he⟩ := h b; exact ⟨u, hu, he⟩)
  exact ⟨hc, hj, hcover, fun f => ⟨fun hf => hf ▸ hcover f, codeRaw_fixes_of_typedCover⟩⟩

/-! ## Density attainment -/

/-- Exact generated pairs approximate the pair `(BOT, TOP)` in every
finite program context. -/
theorem le_of_exact_pairs (F z : Behavior)
    (h : ∀ q : PairData, GeneratedPair q → Algebra.comp q.1 q.2 = Algebra.denote .identity →
      app F (Algebra.pair q.1 q.2) ≤ z) :
    app F (Algebra.pair ⊥ TOP) ≤ z := by
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨k, hk⟩ := c.represent
  have hn : app (Algebra.comp k F) (Algebra.pair ((⊥ : Behavior), TOP).1 ((⊥ : Behavior), TOP).2) ≠ ⊥ := by
    rwa [Behavior.comp_apply, hk]
  obtain ⟨q, hq, he, hn⟩ := (GeneratedPair.exactDense safety_generated) _ hn
  rw [Behavior.comp_apply, hk] at hn
  intro hz
  exact hn (((c.act_mono (h q hq he)).trans_eq hz).antisymm _root_.bot_le)

theorem probePair_extendAssign_comp {n : Nat} (t : Code n) (ρ σ : Fin n → PairData) :
    probePair (extendAssign (fun i => composePair (ρ i) (σ i))) t =
      composePair (probePair (extendAssign ρ) t) (probePair (extendAssign σ) t) := by
  rw [← probePair_comp]
  congr 1
  funext o
  cases o with
  | none =>
    change (Algebra.denote .identity, Algebra.denote .identity) =
      (Algebra.comp (Algebra.denote .identity) (Algebra.denote .identity),
        Algebra.comp (Algebra.denote .identity) (Algebra.denote .identity))
    rw [Algebra.identity_comp]
  | some i => rfl

/-- Closure from density attainment. For each finite source it suffices to
give a behavior `F` of a pair which bounds the cast at `(BOT, TOP)` and lies
below an admissible instance at every exact generated pair. One attaining
assignment is the special case of a constant `F`. -/
theorem codeRaw_isClosure_of_density {n : Nat} (t : Code n)
    (h : ∀ b : Bohm 0, ∃ F : Behavior,
      app (codeRaw t) (b.denote Fin.elim0) ≤ app F (Algebra.pair ⊥ TOP) ∧
      ∀ q : PairData, GeneratedPair q → Algebra.comp q.1 q.2 = Algebra.denote .identity →
        ∃ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) ∧
          app F (Algebra.pair q.1 q.2) ≤ app (probePair (extendAssign ρ) t).1 (b.denote Fin.elim0)) :
    TypeConstruction.IsClosure (codeRaw t) := by
  apply TypeConstruction.isClosure_of_finite_idempotent _ (codeRaw_extensive t)
  intro b
  obtain ⟨F, hup, hlow⟩ := h b
  refine (app_mono le_rfl hup).trans ?_
  apply (codeRaw_head_le_iff t _ _ []).mpr
  intro ρ hρ
  change app (probePair (extendAssign ρ) t).1 (app F (Algebra.pair ⊥ TOP)) ≤ _
  rw [← Behavior.comp_apply]
  apply le_of_exact_pairs
  intro q hq he
  obtain ⟨σ, hσ, hle⟩ := hlow q hq he
  rw [Behavior.comp_apply]
  refine (app_mono le_rfl hle).trans ?_
  rw [← Behavior.comp_apply]
  have hc := congrArg Prod.fst (probePair_extendAssign_comp t ρ σ)
  change (probePair (extendAssign fun i => composePair (ρ i) (σ i)) t).1 =
    Algebra.comp (probePair (extendAssign ρ) t).1 (probePair (extendAssign σ) t).1 at hc
  rw [← hc]
  exact transport_le_codeRaw t (fun i => Algebra.admissible_comp (hρ i) (hσ i)) _

/-! ## A payload argument at the top level -/

/-- A leading payload argument passes through the cast unchanged: the cast
at `any -> t` is the cast at `t` after application. This holds for every
code `t`, although `any` is negative here. -/
theorem codeRaw_anyArrow_apply {n : Nat} (t : Code n) (f x : Behavior) :
    app (app (codeRaw (.arrow Code.any t)) f) x = app (codeRaw t) (app f x) := by
  have key (z : Behavior) :
      app (app (codeRaw (.arrow Code.any t)) f) x ≤ z ↔ app (codeRaw t) (app f x) ≤ z := by
    have h1 := codeRaw_head_le_iff (.arrow Code.any t) f z [x]
    have h2 := codeRaw_head_le_iff t (app f x) z []
    simp only [applyList] at h1 h2
    rw [h1, h2]
    refine forall_congr' (fun ρ => imp_congr_right (fun _ => ?_))
    rw [probe_retract_at]
    change app _ (app f (app (Algebra.denote .identity) x)) ≤ z ↔ _
    rw [Behavior.identity_apply]
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

theorem codeRaw_anyArrow_isClosure {n : Nat} {t : Code n}
    (h : TypeConstruction.IsClosure (codeRaw t)) :
    TypeConstruction.IsClosure (codeRaw (.arrow Code.any t)) := by
  apply TypeConstruction.isClosure_of_extensive_idempotent (codeRaw_extensive _)
  intro f
  apply ext
  intro x
  rw [codeRaw_anyArrow_apply, codeRaw_anyArrow_apply, h.idempotent]

/-! ## Single assignments do not attain payload codes -/

/-- The payload code `(any -> a) -> a`. -/
def booxCode : Code 1 := .arrow (.arrow Code.any (Code.var 0)) (Code.var 0)

/-- The finite source `fun h => h h`. -/
def selfApply : Bohm 0 := .lam (.head 0 (.cons (.head 0 .nil) .nil))

theorem selfApply_apply (h : Behavior) : app (selfApply.denote Fin.elim0) h = app h h := by
  rw [selfApply, Bohm.denote_lam_apply]
  rfl

private theorem boox_instance_at_identity (r s : Behavior) :
    app (app (probePair (extendAssign (fun _ : Fin 1 => (r, s))) booxCode).1
      (selfApply.denote Fin.elim0)) (Algebra.denote .identity) = app r (app s s) := by
  rw [booxCode, probe_retract_at, selfApply_apply, probe_section_at]
  change app r (app s (app (Algebra.denote .identity) (app (Algebra.denote .identity)
    (app (probePair _ (.arrow Code.any (Code.var 0))).2 (Algebra.denote .identity))))) = _
  rw [Behavior.identity_apply, Behavior.identity_apply]
  congr 2
  apply ext
  intro x
  rw [probe_section_at]
  change app s (app (Algebra.denote .identity) (app (Algebra.denote .identity) x)) = _
  rw [Behavior.identity_apply, Behavior.identity_apply]

/-- The payload cast sends `fun h => h h` to a value whose application to
the identity is TOP. -/
theorem boox_selfApply_identity :
    app (app (codeRaw booxCode) (selfApply.denote Fin.elim0)) (Algebra.denote .identity) = TOP := by
  apply le_antisymm _root_.le_top
  have h := le_of_exact_sections (Algebra.denote .identity)
    (app (app (codeRaw booxCode) (selfApply.denote Fin.elim0)) (Algebra.denote .identity))
  rw [Behavior.identity_apply] at h
  apply h
  intro q _ he
  rw [Behavior.identity_apply]
  have hb := (codeRaw_head_le_iff booxCode (selfApply.denote Fin.elim0) _
    [Algebra.denote .identity]).mp le_rfl (fun _ => q)
    (fun _ => (Algebra.admissible_iff _ _).mpr (fun x => by
      change app q.1 (app q.2 x) ≤ x
      rw [← Behavior.comp_apply, he, Behavior.identity_apply]))
  simp only [applyList] at hb
  have hq : (fun _ : Fin 1 => q) = fun _ => (q.1, q.2) := rfl
  rw [hq, boox_instance_at_identity, ← Behavior.comp_apply, he, Behavior.identity_apply] at hb
  exact hb

/-- No admissible assignment attains the payload cast on `fun h => h h`. -/
theorem boox_not_attained :
    ¬ ∃ ρ : Fin 1 → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) ∧
      app (codeRaw booxCode) (selfApply.denote Fin.elim0) =
        app (probePair (extendAssign ρ) booxCode).1 (selfApply.denote Fin.elim0) := by
  rintro ⟨ρ, hρ, he⟩
  let r := (ρ 0).1
  let s := (ρ 0).2
  have hρ' : ρ = fun _ => (r, s) := funext (fun i => by rw [Subsingleton.elim i 0])
  have hadm : ∀ x, app r (app s x) ≤ x := (Algebra.admissible_iff r s).mp (hρ 0)
  have h := boox_selfApply_identity
  rw [he, hρ', boox_instance_at_identity] at h
  have hs : s = TOP := _root_.le_top.antisymm (h.symm.le.trans (hadm s))
  have hr : app r TOP = ⊥ := by
    have h0 := hadm ⊥
    rw [hs, top_apply] at h0
    exact le_antisymm h0 _root_.bot_le
  rw [hs, top_apply, hr] at h
  exact Behavior.bot_ne_top h

end Hstar.Hereditary
