module

public import Hstar.Diffusion.Quadratic.PredicateFiniteRange
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedOrder
import Hstar.Pomagma.CompletedTypes

/-!
# Endpoint-propagation and identity/composition Horn clauses on `Completion`

Certifies two right-endpoint propagation predicates on `Hstar.Observation.Completion`:

- `strictTopProp = {x | APP(x, BOT) = BOT ∧ APP(x, TOP) = TOP}`, which is provably
  disjoint from `TOP`, `BOT`, `topBotSet`, and `leftErasers .app`, and feeds
  right-side `APP`/`COMP` mass into `TOP`, `BOT`, and `topBotSet`.
- `strictNonTran = {x ∈ strictTopProp | APP(APP(x, I), BOT) = BOT ∧ APP(APP(x, I), TOP) = TOP}`,
  which is provably disjoint from `leftErasers .tran` and `finTB`, enabling
  disjoint-sum packing alongside `FIN_TB` and `TRAN_ERASER`.

Also certifies high-leverage `I`-production and `COMP`/`TRAN`/`WB` erasure Horn
clauses (`TRAN(K, _) = I`, `SUBS(K, _) = I`, `APP(B, I) = I`, `APP(CB, I) = I`,
`COMP(I, tranEraser)`, `COMP(B, tranEraser)`, `TRAN(e3Erasers, _)`, `APP(WB, appEraser)`).
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Hstar.Observation
open Hstar.Observation.Completion
open Hstar.Pomagma.Completed

namespace FiveOp

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "W" => embed (Algebra.denote Term.w)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "D" => embed Behavior.div
local notation "T" => embed Behavior.rawSemi
local notation "A" => embed Behavior.aConstructor
local notation "CB" => Completion.app C B
local notation "WB" => Completion.app W B

/-- Strict `TOP`-propagators: elements fixing both `BOT` and `TOP` under application. -/
def strictTopProp : Set Completion :=
  {x | Completion.app x BOT = BOT ∧ Completion.app x TOP = TOP}

/-- Non-`TRAN`-erasing strict `TOP`-propagators: elements of `strictTopProp` whose
application to `I` also lies in `strictTopProp`. -/
def strictNonTran : Set Completion :=
  {x | x ∈ strictTopProp ∧ Completion.app x I ∈ strictTopProp}

theorem strictTopProp_iff_endpoints (x : Completion) :
    x ∈ strictTopProp ↔ Completion.app x BOT ≤ BOT ∧ TOP ≤ Completion.app x TOP := by
  constructor
  · rintro ⟨hb, ht⟩
    exact ⟨hb.le, ht.ge⟩
  · rintro ⟨hb, ht⟩
    exact ⟨le_antisymm hb (embed_bot_le _), le_antisymm (le_embed_top _) ht⟩

theorem strictNonTran_subset_strictTopProp : strictNonTran ⊆ strictTopProp :=
  fun _ hx => hx.1

/-! ### Disjointness theorems for `strictTopProp` and `strictNonTran` -/

theorem top_not_mem_strictTopProp : TOP ∉ strictTopProp := by
  intro hx
  have h := hx.1
  rw [top_apply] at h
  exact bot_ne_top h.symm

theorem bot_not_mem_strictTopProp : BOT ∉ strictTopProp := by
  intro hx
  have h := hx.2
  rw [bot_apply] at h
  exact bot_ne_top h

theorem disjoint_strictTopProp_topBotSet : Disjoint strictTopProp topBotSet := by
  rw [Set.disjoint_left]
  rintro x hx (rfl | rfl)
  · exact bot_not_mem_strictTopProp hx
  · exact top_not_mem_strictTopProp hx

theorem disjoint_strictTopProp_leftErasers_app {A_gen : Type} (gen : A_gen → Completion) :
    Disjoint strictTopProp (leftErasers (algebra gen) .app) := by
  rw [Set.disjoint_left]
  intro x hx he
  have h := he BOT TOP
  change Completion.app x BOT = Completion.app x TOP at h
  rw [hx.1, hx.2] at h
  exact bot_ne_top h

theorem disjoint_strictNonTran_leftErasers_tran {A_gen : Type} (gen : A_gen → Completion) :
    Disjoint strictNonTran (leftErasers (algebra gen) .tran) := by
  rw [Set.disjoint_left]
  intro x hx he
  have h := ((leftErasers_tran_iff gen x).mp he I) BOT TOP
  change Completion.app (Completion.app x I) BOT = Completion.app (Completion.app x I) TOP at h
  rw [hx.2.1, hx.2.2] at h
  exact bot_ne_top h

theorem disjoint_strictNonTran_finTB : Disjoint strictNonTran finTB := by
  have hsub : finTB ⊆ leftErasers (algebra (fun () => BOT)) .tran :=
    finTB_subset_leftErasers_tran _
  exact (disjoint_strictNonTran_leftErasers_tran _).mono_right hsub

/-! ### Right-side propagation into `TOP`, `BOT`, and `topBotSet` -/

theorem app_strictTopProp_top {x : Completion} (hx : x ∈ strictTopProp) :
    Completion.app x TOP = TOP :=
  hx.2

theorem app_strictTopProp_bot {x : Completion} (hx : x ∈ strictTopProp) :
    Completion.app x BOT = BOT :=
  hx.1

theorem app_strictTopProp_topBot {x y : Completion}
    (hx : x ∈ strictTopProp) (hy : y ∈ topBotSet) :
    Completion.app x y ∈ topBotSet := by
  rcases hy with rfl | rfl
  · exact Or.inl hx.1
  · exact Or.inr hx.2

theorem comp_strictTopProp_top {x : Completion} (hx : x ∈ strictTopProp) :
    eval .comp x TOP = TOP := by
  apply ext_app
  intro z
  rw [eval, Completion.comp_apply, top_apply, hx.2]

theorem comp_strictTopProp_bot {x : Completion} (hx : x ∈ strictTopProp) :
    eval .comp x BOT = BOT := by
  apply ext_app
  intro z
  rw [eval, Completion.comp_apply, bot_apply, hx.1]

theorem comp_strictTopProp_topBot {x y : Completion}
    (hx : x ∈ strictTopProp) (hy : y ∈ topBotSet) :
    eval .comp x y ∈ topBotSet := by
  rcases hy with rfl | rfl
  · exact Or.inl (comp_strictTopProp_bot hx)
  · exact Or.inr (comp_strictTopProp_top hx)

/-! ### Generator memberships in `strictTopProp` and `strictNonTran` -/

theorem i_mem_strictTopProp : I ∈ strictTopProp :=
  ⟨Completion.identity_apply BOT, Completion.identity_apply TOP⟩

theorem k_mem_strictTopProp : K ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro z; rw [k_apply, bot_apply]
  · apply ext_app; intro z; rw [k_apply, top_apply]

theorem b_mem_strictTopProp : B ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro y; apply ext_app; intro z
    change Completion.app (Completion.comp BOT y) z = Completion.app (Completion.app BOT y) z
    rw [Completion.comp_apply, bot_apply, bot_apply, bot_apply]
  · apply ext_app; intro y; apply ext_app; intro z
    change Completion.app (Completion.comp TOP y) z = Completion.app (Completion.app TOP y) z
    rw [Completion.comp_apply, top_apply, top_apply, top_apply]

theorem c_mem_strictTopProp : C ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro y; apply ext_app; intro z
    rw [tran_apply, bot_apply, bot_apply, bot_apply]
  · apply ext_app; intro y; apply ext_app; intro z
    rw [tran_apply, top_apply, top_apply, top_apply]

theorem s_mem_strictTopProp : S ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro y; apply ext_app; intro z
    rw [subs_apply, bot_apply, bot_apply, bot_apply, bot_apply]
  · apply ext_app; intro y; apply ext_app; intro z
    rw [subs_apply, top_apply, top_apply, top_apply, top_apply]

theorem w_mem_strictTopProp : W ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro z
    rw [copy_apply, bot_apply, bot_apply]
  · apply ext_app; intro z
    rw [copy_apply, top_apply, top_apply]

theorem wb_mem_strictTopProp : WB ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro z
    rw [copy_apply]
    change Completion.app (Completion.comp BOT BOT) z = Completion.app BOT z
    rw [Completion.comp_apply, bot_apply, bot_apply]
  · apply ext_app; intro z
    rw [copy_apply]
    change Completion.app (Completion.comp TOP TOP) z = Completion.app TOP z
    rw [Completion.comp_apply, top_apply, top_apply]

theorem y_mem_strictTopProp : Y ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · exact le_antisymm (Y_le (bot_apply BOT).le) (embed_bot_le _)
  · refine le_antisymm (le_embed_top _) ?_
    rw [app_embed, embed_le_iff, Behavior.leastFixedPoint_apply]
    have h1 : Behavior.unfold Top.top 1 ≤ Behavior.fixed Top.top :=
      Behavior.unfold_le_fixed Top.top 1
    simpa [Behavior.unfold, Behavior.top_apply] using h1

theorem div_mem_strictTopProp : D ∈ strictTopProp := by
  refine ⟨div_bot, ?_⟩
  rcases div_cases TOP with h | h
  · exact (bot_ne_top h.symm).elim
  · exact h

theorem semi_mem_strictTopProp : T ∈ strictTopProp := by
  refine ⟨?_, fixes_top semi_closed⟩
  rw [app_embed]
  exact congrArg embed ((TestingLogic.rawSemi_fixed_iff ⊥).mpr (Or.inl rfl))

theorem a_mem_strictTopProp : A ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · rw [app_embed]
    refine le_antisymm ?_ (embed_bot_le _)
    rw [embed_le_iff]
    exact (Behavior.aConstructor_head_le_iff ⊥ [] ⊥).mpr fun r s _ => by
      simp [Behavior.bot_apply, Behavior.applyList]
  · refine le_antisymm (le_embed_top _) ?_
    have hpair : Completion.pair I I ≤ A := by
      have ha : A = Completion.A := aConstructor_eq_A
      rw [ha, A_eq_sSup_completedPairs]
      apply le_sSup
      refine ⟨I, I, ?_, rfl⟩
      apply le_of_app_le; intro x
      rw [Completion.comp_apply, Completion.identity_apply, Completion.identity_apply]
    have htop : Completion.app (Completion.pair I I) TOP = TOP := by
      rw [Completion.pair, app_embed, app_embed, app_embed]
      have h : Algebra.app (Algebra.app (Algebra.app (Algebra.denote .pair)
          (Algebra.denote .identity)) (Algebra.denote .identity)) (Top.top : Behavior) = Top.top := by
        rw [Algebra.pair_apply]
        change Behavior.app (Behavior.app (Top.top : Behavior) (Algebra.denote .identity))
          (Algebra.denote .identity) = Top.top
        rw [Behavior.top_apply, Behavior.top_apply]
      exact congrArg embed h
    exact htop.ge.trans (app_mono hpair le_rfl)

theorem app_b_i_eq_i : Completion.app B I = I := by
  apply ext_app; intro y; apply ext_app; intro z
  change Completion.app (Completion.comp I y) z = Completion.app (Completion.app I y) z
  rw [Completion.comp_apply, Completion.identity_apply, Completion.identity_apply]

theorem app_cb_i_eq_i : Completion.app CB I = I := by
  apply ext_app; intro y; apply ext_app; intro z
  rw [tran_apply]
  change Completion.app (Completion.comp y I) z = Completion.app (Completion.app I y) z
  rw [Completion.comp_apply, Completion.identity_apply, Completion.identity_apply]

theorem i_mem_strictNonTran : I ∈ strictNonTran :=
  ⟨i_mem_strictTopProp, by rw [Completion.identity_apply]; exact i_mem_strictTopProp⟩

theorem b_mem_strictNonTran : B ∈ strictNonTran :=
  ⟨b_mem_strictTopProp, by rw [app_b_i_eq_i]; exact i_mem_strictTopProp⟩

theorem w_mem_strictNonTran : W ∈ strictNonTran := by
  refine ⟨w_mem_strictTopProp, ⟨?_, ?_⟩⟩
  · rw [copy_apply, Completion.identity_apply, bot_apply]
  · rw [copy_apply, Completion.identity_apply, top_apply]

theorem wb_mem_strictNonTran : WB ∈ strictNonTran := by
  refine ⟨wb_mem_strictTopProp, ⟨?_, ?_⟩⟩
  · rw [copy_apply, app_b_i_eq_i, Completion.identity_apply, Completion.identity_apply]
  · rw [copy_apply, app_b_i_eq_i, Completion.identity_apply, Completion.identity_apply]

theorem semi_mem_strictNonTran : T ∈ strictNonTran := by
  refine ⟨semi_mem_strictTopProp, ?_⟩
  have hsi : Completion.app T I = I := by
    rw [app_embed]
    exact congrArg embed ((TestingLogic.rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl)))
  rw [hsi]
  exact i_mem_strictTopProp

/-! ### Five-operation closure laws for `strictTopProp` and `strictNonTran` -/

theorem app_i_mem_strictTopProp {x : Completion} (hx : x ∈ strictTopProp) :
    Completion.app I x ∈ strictTopProp := by
  rw [Completion.identity_apply]; exact hx

theorem app_b_mem_strictTopProp {x : Completion} (hx : x ∈ strictTopProp) :
    Completion.app B x ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro z
    change Completion.app (Completion.comp x BOT) z = Completion.app BOT z
    rw [Completion.comp_apply, bot_apply, hx.1]
  · apply ext_app; intro z
    change Completion.app (Completion.comp x TOP) z = Completion.app TOP z
    rw [Completion.comp_apply, top_apply, hx.2]

theorem app_cb_mem_strictTopProp (y : Completion) :
    Completion.app CB y ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · apply ext_app; intro z
    rw [tran_apply]
    change Completion.app (Completion.comp BOT y) z = Completion.app BOT z
    rw [Completion.comp_apply, bot_apply, bot_apply]
  · apply ext_app; intro z
    rw [tran_apply]
    change Completion.app (Completion.comp TOP y) z = Completion.app TOP z
    rw [Completion.comp_apply, top_apply, top_apply]

theorem comp_mem_strictTopProp {x y : Completion}
    (hx : x ∈ strictTopProp) (hy : y ∈ strictTopProp) :
    eval .comp x y ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · rw [eval, Completion.comp_apply, hy.1, hx.1]
  · rw [eval, Completion.comp_apply, hy.2, hx.2]

theorem tran_mem_strictTopProp_left {x : Completion} (hx : x ∈ strictTopProp) (y : Completion) :
    eval .tran x y ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · rw [eval, tran_apply, hx.1, bot_apply]
  · rw [eval, tran_apply, hx.2, top_apply]

theorem subs_mem_strictTopProp_left {x : Completion} (hx : x ∈ strictTopProp) (y : Completion) :
    eval .subs x y ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · rw [eval, subs_apply, hx.1, bot_apply]
  · rw [eval, subs_apply, hx.2, top_apply]

theorem join_mem_strictTopProp {x y : Completion}
    (hx : x ∈ strictTopProp) (hy : y ∈ strictTopProp) :
    eval .join x y ∈ strictTopProp := by
  refine ⟨?_, ?_⟩
  · change Completion.app (x ⊔ y) BOT = BOT
    rw [sup_app, hx.1, hy.1, sup_idem]
  · change Completion.app (x ⊔ y) TOP = TOP
    rw [sup_app, hx.2, hy.2, sup_idem]

theorem app_i_mem_strictNonTran {x : Completion} (hx : x ∈ strictNonTran) :
    Completion.app I x ∈ strictNonTran := by
  rw [Completion.identity_apply]; exact hx

theorem app_b_strictTopProp_mem_strictNonTran {x : Completion} (hx : x ∈ strictTopProp) :
    Completion.app B x ∈ strictNonTran := by
  refine ⟨app_b_mem_strictTopProp hx, ?_⟩
  have hbi : Completion.app (Completion.app B x) I = x := by
    apply ext_app; intro z
    change Completion.app (Completion.comp x I) z = Completion.app x z
    rw [Completion.comp_apply, Completion.identity_apply]
  rw [hbi]
  exact hx

theorem app_cb_strictTopProp_mem_strictNonTran {y : Completion} (hy : y ∈ strictTopProp) :
    Completion.app CB y ∈ strictNonTran := by
  refine ⟨app_cb_mem_strictTopProp y, ?_⟩
  have hcbi : Completion.app (Completion.app CB y) I = y := by
    apply ext_app; intro z
    rw [tran_apply]
    change Completion.app (Completion.comp I y) z = Completion.app y z
    rw [Completion.comp_apply, Completion.identity_apply]
  rw [hcbi]
  exact hy

theorem comp_i_left_mem_strictNonTran {x : Completion} (hx : x ∈ strictNonTran) :
    eval .comp I x ∈ strictNonTran := by
  have h : eval .comp I x = x := by
    apply ext_app; intro z; rw [eval, Completion.comp_apply, Completion.identity_apply]
  rw [h]; exact hx

theorem comp_i_right_mem_strictNonTran {x : Completion} (hx : x ∈ strictNonTran) :
    eval .comp x I ∈ strictNonTran := by
  have h : eval .comp x I = x := by
    apply ext_app; intro z; rw [eval, Completion.comp_apply, Completion.identity_apply]
  rw [h]; exact hx

theorem join_mem_strictNonTran {x y : Completion}
    (hx : x ∈ strictNonTran) (hy : y ∈ strictNonTran) :
    eval .join x y ∈ strictNonTran := by
  refine ⟨join_mem_strictTopProp hx.1 hy.1, ?_⟩
  change Completion.app (x ⊔ y) I ∈ strictTopProp
  rw [sup_app]
  exact join_mem_strictTopProp hx.2 hy.2

/-! ### Identity-production and `COMP`/`TRAN`/`WB` erasure Horn clauses -/

theorem tran_k_eq_i (y : Completion) : eval .tran K y = I := by
  apply ext_app; intro z
  rw [eval, tran_apply, k_apply, Completion.identity_apply]

theorem subs_k_eq_i (y : Completion) : eval .subs K y = I := by
  apply ext_app; intro z
  rw [eval, subs_apply, k_apply, Completion.identity_apply]

theorem app_f_eq_i (y : Completion) : Completion.app (Completion.app K I) y = I :=
  k_apply I y

theorem comp_i_mem_leftErasers_tran {A_gen : Type} (gen : A_gen → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) :
    eval .comp I e ∈ leftErasers (algebra gen) .tran := by
  have h : eval .comp I e = e := by
    apply ext_app; intro z; rw [eval, Completion.comp_apply, Completion.identity_apply]
  rw [h]; exact he

theorem comp_i_mem_e3Erasers {A_gen : Type} (gen : A_gen → Completion) {e : Completion}
    (he : e ∈ e3Erasers gen) :
    eval .comp I e ∈ e3Erasers gen := by
  have h : eval .comp I e = e := by
    apply ext_app; intro z; rw [eval, Completion.comp_apply, Completion.identity_apply]
  rw [h]; exact he

theorem comp_b_tran_mem_e3Erasers {A_gen : Type} (gen : A_gen → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) :
    eval .comp B e ∈ e3Erasers gen := by
  intro x
  rw [eval, Completion.comp_apply]
  exact app_b_eraser_mem_leftErasers_tran gen (app_tranEraser_mem_leftErasers_app gen he x)

theorem comp_b_tran_mem_leftErasers_tran {A_gen : Type} (gen : A_gen → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .tran) :
    eval .comp B e ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff]
  intro x
  rw [eval, Completion.comp_apply]
  exact app_b_eraser_mem_leftErasers_app gen (app_tranEraser_mem_leftErasers_app gen he x)

theorem tran_e3_mem_leftErasers_tran {A_gen : Type} (gen : A_gen → Completion) {e : Completion}
    (he : e ∈ e3Erasers gen) (y : Completion) :
    eval .tran e y ∈ leftErasers (algebra gen) .tran := by
  rw [leftErasers_tran_iff]
  intro z
  rw [eval, tran_apply]
  exact app_tranEraser_mem_leftErasers_app gen (he z) y

theorem app_wb_eraser_mem_leftErasers_app {A_gen : Type} (gen : A_gen → Completion) {e : Completion}
    (he : e ∈ leftErasers (algebra gen) .app) :
    Completion.app WB e ∈ leftErasers (algebra gen) .app := by
  intro y z
  change Completion.app (Completion.app WB e) y = Completion.app (Completion.app WB e) z
  rw [copy_apply]
  change Completion.app (Completion.comp e e) y = Completion.app (Completion.comp e e) z
  rw [Completion.comp_apply, Completion.comp_apply]
  have h1 : Completion.app e y = Completion.app e z := he y z
  rw [h1]

theorem wb_not_mem_leftErasers_tran {A_gen : Type} (gen : A_gen → Completion) :
    WB ∉ leftErasers (algebra gen) .tran :=
  (Set.disjoint_left.mp (disjoint_strictNonTran_leftErasers_tran gen)) wb_mem_strictNonTran

theorem f_ne_i : Completion.app K I ≠ I := by
  intro h
  have h1 := congrArg (Completion.app · BOT) h
  rw [k_apply, Completion.identity_apply] at h1
  have h2 := congrArg (Completion.app · TOP) h1
  rw [Completion.identity_apply, bot_apply] at h2
  exact bot_ne_top h2.symm

theorem f_ne_b : Completion.app K I ≠ B := by
  intro h
  have h1 := congrArg (Completion.app · BOT) h
  rw [k_apply, b_mem_strictTopProp.1] at h1
  have h2 := congrArg (Completion.app · TOP) h1
  rw [Completion.identity_apply, bot_apply] at h2
  exact bot_ne_top h2.symm

theorem f_ne_cb : Completion.app K I ≠ CB := by
  intro h
  have h1 := congrArg (fun u => Completion.app (Completion.app (Completion.app u TOP) I) BOT) h
  rw [k_apply, Completion.identity_apply, Completion.identity_apply, tran_apply] at h1
  change BOT = Completion.app (Completion.comp I TOP) BOT at h1
  rw [Completion.comp_apply, top_apply, Completion.identity_apply] at h1
  exact bot_ne_top h1

theorem f_ne_top : Completion.app K I ≠ TOP := by
  intro h
  have h1 := congrArg (Completion.app · BOT) h
  rw [k_apply, top_apply] at h1
  exact top_not_mem_strictTopProp (h1 ▸ i_mem_strictTopProp)

theorem f_ne_bot : Completion.app K I ≠ BOT := by
  intro h
  have h1 := congrArg (Completion.app · TOP) h
  rw [k_apply, bot_apply] at h1
  exact bot_not_mem_strictTopProp (h1 ▸ i_mem_strictTopProp)

theorem not_i_mem_e3Erasers {A_gen : Type} (gen : A_gen → Completion) :
    I ∉ e3Erasers gen := by
  intro h
  have hi : Completion.app I I ∈ leftErasers (algebra gen) .tran := h I
  rw [Completion.identity_apply] at hi
  exact not_i_mem_leftErasers_tran gen hi

theorem not_b_mem_e3Erasers {A_gen : Type} (gen : A_gen → Completion) :
    B ∉ e3Erasers gen := by
  intro h
  have hb : Completion.app B I ∈ leftErasers (algebra gen) .tran := h I
  rw [app_b_i_eq_i] at hb
  exact not_i_mem_leftErasers_tran gen hb

end FiveOp
end Hstar.Diffusion.Quadratic
