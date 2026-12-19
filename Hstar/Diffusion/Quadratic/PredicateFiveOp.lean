module

public import Hstar.A.CompletedPairs
public import Hstar.Diffusion.Quadratic.Absorption
public import Hstar.Diffusion.Quadratic.PredicateLimit
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedOrder

/-!
# Five-operation erasure Horn clauses on the completed observation order

Verifies monotonicity, endpoint erasure characterizations, combinatory Horn
clauses, and a sound predicate table for the five binary operations
(`app`, `comp`, `tran`, `subs`, `join`) on `Hstar.Observation.Completion`.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Hstar.Observation
open Hstar.Observation.Completion
open Filter Topology

/-- Five binary combinatory and lattice operations. -/
inductive FiveOp : Type
  | app | comp | tran | subs | join
  deriving DecidableEq

instance : Fintype FiveOp where
  elems := {.app, .comp, .tran, .subs, .join}
  complete b := by cases b <;> simp

namespace FiveOp

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)

/-- Semantic interpretation of the five binary operations on `Completion`. -/
def eval : FiveOp → Completion → Completion → Completion
  | .app, x, y => Completion.app x y
  | .comp, x, y => Completion.comp x y
  | .tran, x, y => Completion.app (Completion.app C x) y
  | .subs, x, y => Completion.app (Completion.app S x) y
  | .join, x, y => x ⊔ y

/-- Five-operation algebra for any generator assignment `gen : A → Completion`. -/
def algebra {A : Type} (gen : A → Completion) : Algebra A FiveOp Completion where
  gen := gen
  op := eval

theorem mono (b : FiveOp) {x x' y y' : Completion} (hx : x ≤ x') (hy : y ≤ y') :
    eval b x y ≤ eval b x' y' := by
  cases b with
  | app => exact app_mono hx hy
  | comp => exact comp_mono hx hy
  | tran => exact app_mono (app_mono le_rfl hx) hy
  | subs => exact app_mono (app_mono le_rfl hx) hy
  | join => exact sup_le_sup hx hy

theorem interval_sound (b : FiveOp) {a1 d1 a2 d2 x y : Completion}
    (hx1 : a1 ≤ x) (hx2 : x ≤ d1) (hy1 : a2 ≤ y) (hy2 : y ≤ d2) :
    eval b a1 a2 ≤ eval b x y ∧ eval b x y ≤ eval b d1 d2 :=
  ⟨mono b hx1 hy1, mono b hx2 hy2⟩

theorem leftEraser_iff_endpoint {A : Type} (gen : A → Completion) (b : FiveOp) (x : Completion) :
    x ∈ leftErasers (algebra gen) b ↔ eval b x TOP ≤ eval b x BOT := by
  constructor
  · intro h
    exact (h TOP BOT).le
  · intro h y z
    have hy : eval b x y = eval b x BOT :=
      le_antisymm ((mono b le_rfl (le_embed_top y)).trans h) (mono b le_rfl (embed_bot_le y))
    have hz : eval b x z = eval b x BOT :=
      le_antisymm ((mono b le_rfl (le_embed_top z)).trans h) (mono b le_rfl (embed_bot_le z))
    exact hy.trans hz.symm

theorem rightEraser_iff_endpoint {A : Type} (gen : A → Completion) (b : FiveOp) (y : Completion) :
    y ∈ rightErasers (algebra gen) b ↔ eval b TOP y ≤ eval b BOT y := by
  constructor
  · intro h
    exact (h TOP BOT).le
  · intro h x z
    have hx : eval b x y = eval b BOT y :=
      le_antisymm ((mono b (le_embed_top x) le_rfl).trans h) (mono b (embed_bot_le x) le_rfl)
    have hz : eval b z y = eval b BOT y :=
      le_antisymm ((mono b (le_embed_top z) le_rfl).trans h) (mono b (embed_bot_le z) le_rfl)
    exact hx.trans hz.symm

theorem comp_bot_left (y : Completion) : eval .comp BOT y = BOT := by
  apply ext_app; intro z
  simp only [eval, Completion.comp_apply, bot_apply]

theorem comp_top_left (y : Completion) : eval .comp TOP y = TOP := by
  apply ext_app; intro z
  simp only [eval, Completion.comp_apply, top_apply]

theorem tran_bot_left (y : Completion) : eval .tran BOT y = BOT := by
  apply ext_app; intro z
  simp only [eval, tran_apply, bot_apply]

theorem tran_top_left (y : Completion) : eval .tran TOP y = TOP := by
  apply ext_app; intro z
  simp only [eval, tran_apply, top_apply]

theorem subs_bot_left (y : Completion) : eval .subs BOT y = BOT := by
  apply ext_app; intro z
  simp only [eval, subs_apply, bot_apply]

theorem subs_top_left (y : Completion) : eval .subs TOP y = TOP := by
  apply ext_app; intro z
  simp only [eval, subs_apply, top_apply]

theorem join_top_left (y : Completion) : eval .join TOP y = TOP :=
  sup_eq_left.mpr (le_embed_top y)

theorem join_top_right (x : Completion) : eval .join x TOP = TOP :=
  sup_eq_right.mpr (le_embed_top x)

theorem eval_sup_left (b : FiveOp) (hb : b ≠ .join) (x y z : Completion) :
    eval b (x ⊔ y) z = eval b x z ⊔ eval b y z := by
  cases b with
  | app => exact sup_app x y z
  | comp =>
    apply ext_app; intro w
    simp only [eval, Completion.comp_apply, sup_app]
  | tran =>
    apply ext_app; intro w
    simp only [eval, tran_apply, sup_app]
  | subs =>
    apply ext_app; intro w
    simp only [eval, subs_apply, sup_app]
  | join => exact (hb rfl).elim

theorem leftErasers_comp_eq_app {A : Type} (gen : A → Completion) :
    leftErasers (algebra gen) .comp = leftErasers (algebra gen) .app := by
  ext x
  constructor
  · intro hx y z
    have h := congrArg (Completion.app · BOT) (hx (Completion.app K y) (Completion.app K z))
    simpa only [algebra, eval, Completion.comp_apply, k_apply] using h
  · intro hx y z
    apply ext_app; intro w
    simpa only [algebra, eval, Completion.comp_apply] using
      hx (Completion.app y w) (Completion.app z w)

theorem leftErasers_tran_iff {A : Type} (gen : A → Completion) (x : Completion) :
    x ∈ leftErasers (algebra gen) .tran ↔
      ∀ z, Completion.app x z ∈ leftErasers (algebra gen) .app := by
  constructor
  · intro hx z y1 y2
    have h := congrArg (Completion.app · z) (hx y1 y2)
    simpa only [algebra, eval, tran_apply] using h
  · intro hx y1 y2
    apply ext_app; intro z
    simpa only [algebra, eval, tran_apply] using hx z y1 y2

theorem leftErasers_subs_eq_tran {A : Type} (gen : A → Completion) :
    leftErasers (algebra gen) .subs = leftErasers (algebra gen) .tran := by
  ext x
  rw [leftErasers_tran_iff]
  constructor
  · intro hx z y1 y2
    have h := congrArg (Completion.app · z) (hx (Completion.app K y1) (Completion.app K y2))
    simpa only [algebra, eval, subs_apply, k_apply] using h
  · intro hx y1 y2
    apply ext_app; intro z
    simpa only [algebra, eval, subs_apply] using hx z (Completion.app y1 z) (Completion.app y2 z)

theorem top_mem_leftErasers {A : Type} (gen : A → Completion) (b : FiveOp) :
    TOP ∈ leftErasers (algebra gen) b := by
  intro y z
  cases b with
  | app => simp only [algebra, eval, top_apply]
  | comp => simp only [algebra, comp_top_left]
  | tran => simp only [algebra, tran_top_left]
  | subs => simp only [algebra, subs_top_left]
  | join => simp only [algebra, join_top_left]

theorem top_mem_rightErasers_join {A : Type} (gen : A → Completion) :
    TOP ∈ rightErasers (algebra gen) .join := by
  intro x z
  simp only [algebra, join_top_right]

theorem bot_mem_leftErasers {A : Type} (gen : A → Completion) (b : FiveOp) (hb : b ≠ .join) :
    BOT ∈ leftErasers (algebra gen) b := by
  intro y z
  cases b with
  | app => simp only [algebra, eval, bot_apply]
  | comp => simp only [algebra, comp_bot_left]
  | tran => simp only [algebra, tran_bot_left]
  | subs => simp only [algebra, subs_bot_left]
  | join => exact (hb rfl).elim

theorem app_k_mem_leftErasers_app {A : Type} (gen : A → Completion) (y : Completion) :
    Completion.app K y ∈ leftErasers (algebra gen) .app := by
  intro z w
  simp only [algebra, eval, k_apply]

theorem app_k_mem_leftErasers_comp {A : Type} (gen : A → Completion) (y : Completion) :
    Completion.app K y ∈ leftErasers (algebra gen) .comp := by
  rw [leftErasers_comp_eq_app]
  exact app_k_mem_leftErasers_app gen y

theorem k_mem_leftErasers_tran {A : Type} (gen : A → Completion) :
    K ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff]
  exact app_k_mem_leftErasers_app gen

theorem k_mem_leftErasers_subs {A : Type} (gen : A → Completion) :
    K ∈ leftErasers (algebra gen) .subs := by
  rw [leftErasers_subs_eq_tran]
  exact k_mem_leftErasers_tran gen

theorem app_tranEraser_mem_leftErasers_app {A : Type} (gen : A → Completion) {x : Completion}
    (hx : x ∈ leftErasers (algebra gen) .tran) (y : Completion) :
    Completion.app x y ∈ leftErasers (algebra gen) .app :=
  (leftErasers_tran_iff gen x).mp hx y

theorem app_tranEraser_mem_leftErasers_comp {A : Type} (gen : A → Completion) {x : Completion}
    (hx : x ∈ leftErasers (algebra gen) .tran) (y : Completion) :
    Completion.app x y ∈ leftErasers (algebra gen) .comp := by
  rw [leftErasers_comp_eq_app]
  exact app_tranEraser_mem_leftErasers_app gen hx y

theorem app_k_eraser_mem_leftErasers_tran {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app K e ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff]
  intro z
  simpa only [k_apply] using he

theorem app_k_eraser_mem_leftErasers_subs {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app K e ∈ leftErasers (algebra gen) .subs := by
  rw [leftErasers_subs_eq_tran]
  exact app_k_eraser_mem_leftErasers_tran gen he

theorem comp_left_mem_leftErasers_app {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) (y : Completion) :
    eval .comp e y ∈ leftErasers (algebra gen) .app := by
  intro z w
  simpa only [algebra, eval, Completion.comp_apply] using
    he (Completion.app y z) (Completion.app y w)

theorem comp_left_mem_leftErasers_comp {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) (y : Completion) :
    eval .comp e y ∈ leftErasers (algebra gen) .comp := by
  rw [leftErasers_comp_eq_app]
  exact comp_left_mem_leftErasers_app gen he y

theorem comp_right_mem_leftErasers_app {A : Type} (gen : A → Completion) (x : Completion)
    {e : Completion} (he : e ∈ leftErasers (algebra gen) .app) :
    eval .comp x e ∈ leftErasers (algebra gen) .app := by
  intro z w
  simp only [algebra, eval, Completion.comp_apply]
  exact congrArg (Completion.app x) (he z w)

theorem comp_right_mem_leftErasers_comp {A : Type} (gen : A → Completion) (x : Completion)
    {e : Completion} (he : e ∈ leftErasers (algebra gen) .app) :
    eval .comp x e ∈ leftErasers (algebra gen) .comp := by
  rw [leftErasers_comp_eq_app]
  exact comp_right_mem_leftErasers_app gen x he

theorem comp_left_tran_mem_leftErasers_tran {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) (y : Completion) :
    eval .comp e y ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff] at he ⊢
  intro z
  simpa only [eval, Completion.comp_apply] using he (Completion.app y z)

theorem comp_left_tran_mem_leftErasers_subs {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) (y : Completion) :
    eval .comp e y ∈ leftErasers (algebra gen) .subs := by
  rw [leftErasers_subs_eq_tran]
  exact comp_left_tran_mem_leftErasers_tran gen he y

theorem tran_left_mem_leftErasers_app {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) (y : Completion) :
    eval .tran e y ∈ leftErasers (algebra gen) .app := by
  intro z w
  simp only [algebra, eval, tran_apply]
  exact congrArg (fun u => Completion.app u y) (he z w)

theorem tran_left_mem_leftErasers_comp {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) (y : Completion) :
    eval .tran e y ∈ leftErasers (algebra gen) .comp := by
  rw [leftErasers_comp_eq_app]
  exact tran_left_mem_leftErasers_app gen he y

theorem app_b_eraser_mem_leftErasers_app {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app B e ∈ leftErasers (algebra gen) .app := by
  intro y z
  change Completion.comp e y = Completion.comp e z
  exact (leftErasers_comp_eq_app gen ▸ he) y z

theorem app_b_eraser_mem_leftErasers_tran {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app B e ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff]
  intro y
  exact comp_left_mem_leftErasers_app gen he y

theorem app_c_eraser_mem_leftErasers_tran {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app C e ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff]
  intro y
  exact tran_left_mem_leftErasers_app gen he y

theorem app_c_tranEraser_mem_leftErasers_app {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) :
    Completion.app C e ∈ leftErasers (algebra gen) .app :=
  fun y z => he y z

theorem app_s_tranEraser_mem_leftErasers_app {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) :
    Completion.app S e ∈ leftErasers (algebra gen) .app :=
  fun y z => (leftErasers_subs_eq_tran gen ▸ he) y z

theorem subs_both_mem_leftErasers_app {A : Type} (gen : A → Completion) {e1 e2 : Completion}
    (h1 : e1 ∈ leftErasers (algebra gen) .app) (h2 : e2 ∈ leftErasers (algebra gen) .app) :
    eval .subs e1 e2 ∈ leftErasers (algebra gen) .app := by
  intro z w
  simp only [algebra, eval, subs_apply]
  exact congrArg₂ Completion.app (h1 z w) (h2 z w)

theorem subs_both_mem_leftErasers_comp {A : Type} (gen : A → Completion) {e1 e2 : Completion}
    (h1 : e1 ∈ leftErasers (algebra gen) .app) (h2 : e2 ∈ leftErasers (algebra gen) .app) :
    eval .subs e1 e2 ∈ leftErasers (algebra gen) .comp := by
  rw [leftErasers_comp_eq_app]
  exact subs_both_mem_leftErasers_app gen h1 h2

theorem join_mem_leftErasers {A : Type} (gen : A → Completion) (b : FiveOp) (hb : b ≠ .join)
    {e1 e2 : Completion} (h1 : e1 ∈ leftErasers (algebra gen) b)
    (h2 : e2 ∈ leftErasers (algebra gen) b) :
    eval .join e1 e2 ∈ leftErasers (algebra gen) b := by
  intro z w
  change eval b (e1 ⊔ e2) z = eval b (e1 ⊔ e2) w
  rw [eval_sup_left b hb, eval_sup_left b hb]
  exact congrArg₂ (· ⊔ ·) (h1 z w) (h2 z w)

/-- `COMP(K, I)` is not an `APP`-left-eraser: applying it to `TOP` vs `BOT` yields `K TOP` vs `K BOT`. -/
theorem not_comp_k_i_mem_leftErasers_app {A : Type} (gen : A → Completion) :
    eval .comp K I ∉ leftErasers (algebra gen) .app := by
  intro h
  have h1 := congrArg (Completion.app · BOT) (h TOP BOT)
  simp only [algebra, eval, Completion.comp_apply, Completion.identity_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

/-- Identity preserves both 1-arg and 2-arg left-erasers under application. -/
theorem app_i_mem_leftErasers_app {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app I e ∈ leftErasers (algebra gen) .app := by
  simpa only [Completion.identity_apply] using he

theorem app_i_mem_leftErasers_tran {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) :
    Completion.app I e ∈ leftErasers (algebra gen) .tran := by
  simpa only [Completion.identity_apply] using he

/-- `APP(CB, e)` maps `y` to `COMP(y, e)`, which is an `APP`-left-eraser whenever `e` is. -/
theorem app_cb_eraser_mem_leftErasers_tran {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app (Completion.app C B) e ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff]
  intro y
  have h : Completion.app (Completion.app (Completion.app C B) e) y = eval .comp y e := by
    rw [tran_apply]; rfl
  rw [h]
  exact comp_right_mem_leftErasers_app gen y he

/-- Depth-3 erasers: elements `x` such that `APP(x, y)` is a 2-arg (`TRAN`) left-eraser. -/
def e3Erasers {A : Type} (gen : A → Completion) : Set Completion :=
  {x | ∀ y, Completion.app x y ∈ leftErasers (algebra gen) .tran}

theorem top_mem_e3Erasers {A : Type} (gen : A → Completion) : TOP ∈ e3Erasers gen := by
  intro y; rw [top_apply]; exact top_mem_leftErasers gen .tran

theorem bot_mem_e3Erasers {A : Type} (gen : A → Completion) : BOT ∈ e3Erasers gen := by
  intro y; rw [bot_apply]; exact bot_mem_leftErasers gen .tran (by decide)

theorem app_e3_mem_leftErasers_tran {A : Type} (gen : A → Completion) {x : Completion}
    (hx : x ∈ e3Erasers gen) (y : Completion) :
    Completion.app x y ∈ leftErasers (algebra gen) .tran :=
  hx y

theorem app_i_mem_e3Erasers {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ e3Erasers gen) : Completion.app I e ∈ e3Erasers gen := by
  simpa only [Completion.identity_apply] using he

theorem app_k_tran_mem_e3Erasers {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) : Completion.app K e ∈ e3Erasers gen := by
  intro y; simpa only [k_apply] using he

theorem app_b_tran_mem_e3Erasers {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) : Completion.app B e ∈ e3Erasers gen := by
  intro y
  change eval .comp e y ∈ leftErasers (algebra gen) .tran
  exact comp_left_tran_mem_leftErasers_tran gen he y

theorem comp_left_e3_mem_e3Erasers {A : Type} (gen : A → Completion) {e : Completion}
    (he : e ∈ e3Erasers gen) (y : Completion) : eval .comp e y ∈ e3Erasers gen := by
  intro z; simpa only [eval, Completion.comp_apply] using he (Completion.app y z)

theorem join_mem_e3Erasers {A : Type} (gen : A → Completion) {e1 e2 : Completion}
    (h1 : e1 ∈ e3Erasers gen) (h2 : e2 ∈ e3Erasers gen) :
    eval .join e1 e2 ∈ e3Erasers gen := by
  intro y
  change Completion.app (e1 ⊔ e2) y ∈ leftErasers (algebra gen) .tran
  rw [sup_app]
  exact join_mem_leftErasers gen .tran (by decide) (h1 y) (h2 y)

-- Disjointness of named combinators from `leftErasers .tran` and from each other.

theorem not_i_mem_leftErasers_tran {A : Type} (gen : A → Completion) :
    I ∉ leftErasers (algebra gen) .tran := by
  intro h
  have h1 := ((leftErasers_tran_iff gen I).mp h I) TOP BOT
  simp only [algebra, eval, Completion.identity_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem not_b_mem_leftErasers_tran {A : Type} (gen : A → Completion) :
    B ∉ leftErasers (algebra gen) .tran := by
  intro h
  have h1 := congrArg (Completion.app · BOT)
    (((leftErasers_tran_iff gen B).mp h I) (Completion.app K TOP) (Completion.app K BOT))
  change Completion.app (Completion.comp I (Completion.app K TOP)) BOT =
    Completion.app (Completion.comp I (Completion.app K BOT)) BOT at h1
  simp only [Completion.comp_apply, Completion.identity_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem not_c_mem_leftErasers_tran {A : Type} (gen : A → Completion) :
    C ∉ leftErasers (algebra gen) .tran := by
  intro h
  have h1 := congrArg (Completion.app · I)
    (((leftErasers_tran_iff gen C).mp h I) TOP BOT)
  simp only [algebra, eval, tran_apply, Completion.identity_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem not_s_mem_leftErasers_tran {A : Type} (gen : A → Completion) :
    S ∉ leftErasers (algebra gen) .tran := by
  intro h
  have h1 := congrArg (Completion.app · I)
    (((leftErasers_tran_iff gen S).mp h I) (Completion.app K TOP) (Completion.app K BOT))
  simp only [algebra, eval, subs_apply, Completion.identity_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem not_cb_mem_leftErasers_tran {A : Type} (gen : A → Completion) :
    Completion.app C B ∉ leftErasers (algebra gen) .tran := by
  intro h
  have h1 := congrArg (Completion.app · BOT)
    (((leftErasers_tran_iff gen _).mp h I) (Completion.app K TOP) (Completion.app K BOT))
  simp only [algebra, eval, tran_apply] at h1
  change Completion.app (Completion.comp (Completion.app K TOP) I) BOT =
    Completion.app (Completion.comp (Completion.app K BOT) I) BOT at h1
  simp only [Completion.comp_apply, Completion.identity_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem k_ne_top : K ≠ TOP := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app u BOT) TOP) h
  simp only [k_apply, top_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.symm.le

theorem k_ne_bot : K ≠ BOT := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app u TOP) BOT) h
  simp only [k_apply, bot_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem i_ne_b : I ≠ B := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app (Completion.app u K) I) TOP) BOT) h
  change Completion.app (Completion.app (Completion.app (Completion.app I K) I) TOP) BOT =
    Completion.app (Completion.app (Completion.comp K I) TOP) BOT at h1
  simp only [Completion.identity_apply, k_apply, Completion.comp_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.symm.le

theorem i_ne_c : I ≠ C := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u K) TOP) BOT) h
  simp only [Completion.identity_apply, tran_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem i_ne_s : I ≠ S := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u K) TOP) BOT) h
  simp only [Completion.identity_apply, subs_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem i_ne_cb : I ≠ Completion.app C B := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u TOP) (Completion.app K BOT)) BOT) h
  simp only [Completion.identity_apply, tran_apply, top_apply] at h1
  change TOP = Completion.app (Completion.comp (Completion.app K BOT) TOP) BOT at h1
  simp only [Completion.comp_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem b_ne_c : B ≠ C := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app (Completion.app u K) BOT) TOP) TOP) h
  change Completion.app (Completion.app (Completion.comp K BOT) TOP) TOP =
    Completion.app (Completion.app (Completion.app (Completion.app C K) BOT) TOP) TOP at h1
  simp only [Completion.comp_apply, tran_apply, k_apply, bot_apply, top_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.symm.le

theorem b_ne_s : B ≠ S := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u K) (Completion.app K BOT)) TOP) h
  change Completion.app (Completion.comp K (Completion.app K BOT)) TOP =
    Completion.app (Completion.app (Completion.app S K) (Completion.app K BOT)) TOP at h1
  simp only [Completion.comp_apply, subs_apply, k_apply] at h1
  have h2 := congrArg (Completion.app · BOT) h1
  simp only [k_apply, top_apply] at h2
  exact Hstar.Pomagma.Completed.not_top_bot h2.symm.le

theorem b_ne_cb : B ≠ Completion.app C B := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u (Completion.app K TOP)) (Completion.app K BOT)) BOT) h
  change Completion.app (Completion.comp (Completion.app K TOP) (Completion.app K BOT)) BOT =
    Completion.app (Completion.app (Completion.app (Completion.app C B) (Completion.app K TOP)) (Completion.app K BOT)) BOT at h1
  simp only [Completion.comp_apply, tran_apply, k_apply] at h1
  change TOP = Completion.app (Completion.comp (Completion.app K BOT) (Completion.app K TOP)) BOT at h1
  simp only [Completion.comp_apply, k_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem c_ne_s : C ≠ S := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app (Completion.app u (Completion.app C K)) I) BOT) TOP) h
  simp only [tran_apply, subs_apply, k_apply, Completion.identity_apply, bot_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem c_ne_cb : C ≠ Completion.app C B := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u (Completion.app K TOP)) BOT) BOT) h
  simp only [tran_apply, k_apply, top_apply] at h1
  change TOP = Completion.app (Completion.comp BOT (Completion.app K TOP)) BOT at h1
  simp only [Completion.comp_apply, bot_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

theorem s_ne_cb : S ≠ Completion.app C B := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u (Completion.app K TOP)) BOT) BOT) h
  simp only [subs_apply, tran_apply, k_apply, top_apply] at h1
  change TOP = Completion.app (Completion.comp BOT (Completion.app K TOP)) BOT at h1
  simp only [Completion.comp_apply, bot_apply] at h1
  exact Hstar.Pomagma.Completed.not_top_bot h1.le

end FiveOp

/-- Six-predicate Horn event table for the five binary operations on `Completion`. -/
inductive FiveOpEvent where
  | empty | top | topBot | k | appEraser | tranEraser
  deriving DecidableEq

namespace FiveOpEvent

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)

def meaning {A : Type} (gen : A → Completion) : FiveOpEvent → Set Completion
  | empty => ∅
  | top => {TOP}
  | topBot => {x | x = TOP ∨ x = BOT}
  | k => {K}
  | appEraser => leftErasers (FiveOp.algebra gen) .app
  | tranEraser => leftErasers (FiveOp.algebra gen) .tran

def rule : FiveOpEvent → FiveOp → Gate FiveOpEvent
  | empty, _ => .miss
  | top, .join => .either top top
  | top, _ => .left top
  | topBot, .join => .best (.either top top) (.both topBot topBot)
  | topBot, _ => .left topBot
  | k, .join => .both k k
  | k, _ => .miss
  | appEraser, .app => .left tranEraser
  | appEraser, .comp => .either appEraser appEraser
  | appEraser, .tran => .left appEraser
  | appEraser, .subs => .best (.left topBot) (.both appEraser appEraser)
  | appEraser, .join => .best (.either top top) (.both appEraser appEraser)
  | tranEraser, .app => .best (.left topBot) (.both k appEraser)
  | tranEraser, .comp => .left tranEraser
  | tranEraser, .tran => .left topBot
  | tranEraser, .subs => .left topBot
  | tranEraser, .join => .best (.either top top) (.both tranEraser tranEraser)

def l : FiveOp → FiveOpEvent
  | .app => appEraser
  | .comp => appEraser
  | .tran => tranEraser
  | .subs => tranEraser
  | .join => top

def r : FiveOp → FiveOpEvent
  | .join => top
  | _ => empty

/-- Construct the verified 5-op predicate table for any generator set with sound generator flags. -/
def table {A : Type} (gen : A → Completion) (genFlag : FiveOpEvent → A → Bool)
    (hgen : ∀ i a, genFlag i a = true → gen a ∈ meaning gen i) :
    PredicateTable (FiveOp.algebra gen) FiveOpEvent where
  event := meaning gen
  gen := genFlag
  rule := rule
  gen_sound := hgen
  valid i b := by cases i <;> cases b <;> trivial
  sound i b x y h := by
    cases i with
    | empty => cases b <;> contradiction
    | top =>
      cases b <;> simp only [rule, Gate.hits, meaning, Set.mem_singleton_iff] at h
      · subst x; exact top_apply y
      · subst x; exact FiveOp.comp_top_left y
      · subst x; exact FiveOp.tran_top_left y
      · subst x; exact FiveOp.subs_top_left y
      · rcases h with rfl | rfl
        · exact FiveOp.join_top_left y
        · exact FiveOp.join_top_right x
    | topBot =>
      cases b <;> simp only [rule, Gate.hits, meaning, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h
      · rcases h with rfl | rfl
        · exact Or.inl (top_apply y)
        · exact Or.inr (bot_apply y)
      · rcases h with rfl | rfl
        · exact Or.inl (FiveOp.comp_top_left y)
        · exact Or.inr (FiveOp.comp_bot_left y)
      · rcases h with rfl | rfl
        · exact Or.inl (FiveOp.tran_top_left y)
        · exact Or.inr (FiveOp.tran_bot_left y)
      · rcases h with rfl | rfl
        · exact Or.inl (FiveOp.subs_top_left y)
        · exact Or.inr (FiveOp.subs_bot_left y)
      · rcases h with (rfl | rfl) | ⟨hx, hy⟩
        · exact Or.inl (FiveOp.join_top_left y)
        · exact Or.inl (FiveOp.join_top_right x)
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inl (FiveOp.join_top_left _)
          · exact Or.inl (FiveOp.join_top_left _)
          · exact Or.inl (FiveOp.join_top_right _)
          · exact Or.inr (sup_idem _)
    | k =>
      cases b <;> simp only [rule, Gate.hits, meaning, Set.mem_singleton_iff] at h
      rcases h with ⟨rfl, rfl⟩
      exact sup_idem K
    | appEraser =>
      cases b with
      | app =>
        exact FiveOp.app_tranEraser_mem_leftErasers_app gen h y
      | comp =>
        simp only [rule, Gate.hits, meaning] at h
        rcases h with hx | hy
        · exact FiveOp.comp_left_mem_leftErasers_app gen hx y
        · exact FiveOp.comp_right_mem_leftErasers_app gen x hy
      | tran =>
        exact FiveOp.tran_left_mem_leftErasers_app gen h y
      | subs =>
        simp only [rule, Gate.hits, meaning, Set.mem_ofPred_eq] at h
        rcases h with (rfl | rfl) | ⟨hx, hy⟩
        · change FiveOp.eval .subs TOP y ∈ _; rw [FiveOp.subs_top_left]
          exact FiveOp.top_mem_leftErasers gen .app
        · change FiveOp.eval .subs BOT y ∈ _; rw [FiveOp.subs_bot_left]
          exact FiveOp.bot_mem_leftErasers gen .app (by decide)
        · exact FiveOp.subs_both_mem_leftErasers_app gen hx hy
      | join =>
        simp only [rule, Gate.hits, meaning, Set.mem_singleton_iff] at h
        rcases h with (rfl | rfl) | ⟨hx, hy⟩
        · change FiveOp.eval .join TOP y ∈ _; rw [FiveOp.join_top_left]
          exact FiveOp.top_mem_leftErasers gen .app
        · change FiveOp.eval .join x TOP ∈ _; rw [FiveOp.join_top_right]
          exact FiveOp.top_mem_leftErasers gen .app
        · exact FiveOp.join_mem_leftErasers gen .app (by decide) hx hy
    | tranEraser =>
      cases b with
      | app =>
        simp only [rule, Gate.hits, meaning, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h
        rcases h with (rfl | rfl) | ⟨rfl, hy⟩
        · change Completion.app TOP y ∈ _; rw [top_apply]
          exact FiveOp.top_mem_leftErasers gen .tran
        · change Completion.app BOT y ∈ _; rw [bot_apply]
          exact FiveOp.bot_mem_leftErasers gen .tran (by decide)
        · exact FiveOp.app_k_eraser_mem_leftErasers_tran gen hy
      | comp =>
        exact FiveOp.comp_left_tran_mem_leftErasers_tran gen h y
      | tran =>
        simp only [rule, Gate.hits, meaning, Set.mem_ofPred_eq] at h
        rcases h with rfl | rfl
        · change FiveOp.eval .tran TOP y ∈ _; rw [FiveOp.tran_top_left]
          exact FiveOp.top_mem_leftErasers gen .tran
        · change FiveOp.eval .tran BOT y ∈ _; rw [FiveOp.tran_bot_left]
          exact FiveOp.bot_mem_leftErasers gen .tran (by decide)
      | subs =>
        simp only [rule, Gate.hits, meaning, Set.mem_ofPred_eq] at h
        rcases h with rfl | rfl
        · change FiveOp.eval .subs TOP y ∈ _; rw [FiveOp.subs_top_left]
          exact FiveOp.top_mem_leftErasers gen .tran
        · change FiveOp.eval .subs BOT y ∈ _; rw [FiveOp.subs_bot_left]
          exact FiveOp.bot_mem_leftErasers gen .tran (by decide)
      | join =>
        simp only [rule, Gate.hits, meaning, Set.mem_singleton_iff] at h
        rcases h with (rfl | rfl) | ⟨hx, hy⟩
        · change FiveOp.eval .join TOP y ∈ _; rw [FiveOp.join_top_left]
          exact FiveOp.top_mem_leftErasers gen .tran
        · change FiveOp.eval .join x TOP ∈ _; rw [FiveOp.join_top_right]
          exact FiveOp.top_mem_leftErasers gen .tran
        · exact FiveOp.join_mem_leftErasers gen .tran (by decide) hx hy

theorem erasers {A : Type} (gen : A → Completion) (genFlag : FiveOpEvent → A → Bool)
    (hgen : ∀ i a, genFlag i a = true → gen a ∈ meaning gen i) :
    (table gen genFlag hgen).Erasers l r where
  left b x hx := by
    cases b with
    | app => exact hx
    | comp =>
      change x ∈ leftErasers (FiveOp.algebra gen) .app at hx
      rw [← FiveOp.leftErasers_comp_eq_app gen] at hx
      exact hx
    | tran => exact hx
    | subs =>
      change x ∈ leftErasers (FiveOp.algebra gen) .tran at hx
      rw [← FiveOp.leftErasers_subs_eq_tran gen] at hx
      exact hx
    | join =>
      change x = TOP at hx
      subst x
      exact FiveOp.top_mem_leftErasers gen .join
  right b y hy := by
    cases b with
    | join =>
      change y = TOP at hy
      subst y
      exact FiveOp.top_mem_rightErasers_join gen
    | _ => exact False.elim hy

theorem certify {A : Type} (gen : A → Completion) (genFlag : FiveOpEvent → A → Bool)
    (hgen : ∀ i a, genFlag i a = true → gen a ∈ meaning gen i)
    (G : Grammar A FiveOp) {N : ℕ} {v : FiveOpEvent → ℝ}
    (hv : (table gen genFlag hgen).Floors G N v) (k : ℕ) (hp : 0 < G.p) (hl : G.p < 1)
    (hs : PredicateTable.rate G l r ((table gen genFlag hgen).iter G v k) < 1) :
    BoundedEntropy G (FiveOp.algebra gen) ∧
    ∃ μ : Completion → ℝ,
      (∀ x, Tendsto (fun n => (evolve G (FiveOp.algebra gen) n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 ∧ FiniteEntropy μ :=
  (erasers gen genFlag hgen).certify hv k hp hl hs

end FiveOpEvent

end Hstar.Diffusion.Quadratic
