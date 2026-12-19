module

public import Hstar.BasicTypes
public import Hstar.Diffusion.Quadratic.PredicateFiveOp
public import Hstar.Diffusion.Quadratic.PredicateImage
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedOrder
import Hstar.Pomagma.CompletedTypes

/-!
# Five-operation finite-range collapse Horn clauses on the completed observation order

Extends the five-operation erasure certificate with finite-range collapse
predicates (`finTB`, `finSemi`, `appProbe`, and `leftCollapse`) on
`Hstar.Observation.Completion`, certifying `BoundedEntropy` via
`PredicateTable.Floors.finite_collapse`.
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
local notation "D" => embed Behavior.div
local notation "T" => embed Behavior.rawSemi

/-- Two-element finite target set `{BOT, TOP}`. -/
def topBotSet : Set Completion := {BOT, TOP}

/-- Three-element finite probe and target set `{BOT, I, TOP}`. -/
def semiSet : Set Completion := {BOT, I, TOP}

theorem topBotSet_finite : topBotSet.Finite := by
  simp [topBotSet]

theorem semiSet_finite : semiSet.Finite := by
  simp [semiSet]

theorem semiSet_nonempty : semiSet.Nonempty :=
  ⟨BOT, by simp [semiSet]⟩

theorem topBotSet_subset_semiSet : topBotSet ⊆ semiSet := by
  rintro x (rfl | rfl) <;> simp [semiSet]

/-- Functions whose application image lies in `{BOT, TOP}`. -/
def finTB : Set Completion :=
  {x | ∀ y, Completion.app x y ∈ topBotSet}

/-- Functions whose application image lies in `{BOT, I, TOP}`. -/
def finSemi : Set Completion :=
  {x | ∀ y, Completion.app x y ∈ semiSet}

/-- Functions whose application image is attained on the finite probe set `{BOT, I, TOP}`. -/
def appProbe : Set Completion :=
  {x | ∀ y, ∃ t ∈ semiSet, Completion.app x y = Completion.app x t}

theorem bot_ne_top : BOT ≠ TOP := by
  intro h
  have htb : (Top.top : Behavior) ≤ ⊥ := (embed_le_iff _ _).mp h.ge
  exact not_le_of_gt (bot_lt_top : (⊥ : Behavior) < Top.top) htb

theorem rightErasers_app_eq_empty {A : Type} (gen : A → Completion) :
    rightErasers (algebra gen) .app = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have h := hy TOP BOT
  simp only [algebra, eval, top_apply, bot_apply] at h
  exact bot_ne_top h.symm

theorem rightErasers_comp_eq_empty {A : Type} (gen : A → Completion) :
    rightErasers (algebra gen) .comp = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have h := congrArg (Completion.app · BOT) (hy TOP BOT)
  simp only [algebra, eval, Completion.comp_apply, top_apply, bot_apply] at h
  exact bot_ne_top h.symm

theorem rightErasers_tran_eq_empty {A : Type} (gen : A → Completion) :
    rightErasers (algebra gen) .tran = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have h := congrArg (Completion.app · BOT) (hy TOP BOT)
  simp only [algebra, eval, tran_apply, top_apply, bot_apply] at h
  exact bot_ne_top h.symm

theorem rightErasers_subs_eq_empty {A : Type} (gen : A → Completion) :
    rightErasers (algebra gen) .subs = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have h := congrArg (Completion.app · BOT) (hy TOP BOT)
  simp only [algebra, eval, subs_apply, top_apply, bot_apply] at h
  exact bot_ne_top h.symm

/-! ### Two-valued finite-range functions (`finTB`) -/

theorem bot_mem_finTB : BOT ∈ finTB := fun y => Or.inl (bot_apply y)

theorem top_mem_finTB : TOP ∈ finTB := fun y => Or.inr (top_apply y)

theorem div_mem_finTB : D ∈ finTB := by
  intro y
  rcases div_cases y with rfl | hy
  · exact Or.inl div_bot
  · exact Or.inr hy

theorem finTB_subset_finSemi : finTB ⊆ finSemi :=
  fun _ hx y => topBotSet_subset_semiSet (hx y)

theorem app_mem_topBot_of_finTB {x : Completion} (hx : x ∈ finTB) (y : Completion) :
    Completion.app x y = BOT ∨ Completion.app x y = TOP :=
  hx y

theorem tran_eq_self_of_finTB {x : Completion} (hx : x ∈ finTB) (y : Completion) :
    eval .tran x y = x := by
  apply ext_app
  intro z
  rw [eval, tran_apply]
  rcases hx z with hz | hz
  · rw [hz, bot_apply]
  · rw [hz, top_apply]

theorem subs_eq_self_of_finTB {x : Completion} (hx : x ∈ finTB) (y : Completion) :
    eval .subs x y = x := by
  apply ext_app
  intro z
  rw [eval, subs_apply]
  rcases hx z with hz | hz
  · rw [hz, bot_apply]
  · rw [hz, top_apply]

theorem finTB_subset_leftErasers_tran {A : Type} (gen : A → Completion) :
    finTB ⊆ leftErasers (algebra gen) .tran := by
  intro x hx y z
  change eval .tran x y = eval .tran x z
  rw [tran_eq_self_of_finTB hx y, tran_eq_self_of_finTB hx z]

theorem finTB_subset_leftErasers_subs {A : Type} (gen : A → Completion) :
    finTB ⊆ leftErasers (algebra gen) .subs := by
  rw [leftErasers_subs_eq_tran]
  exact finTB_subset_leftErasers_tran gen

theorem comp_mem_finTB_left {x : Completion} (hx : x ∈ finTB) (y : Completion) :
    Completion.comp x y ∈ finTB := by
  intro z
  rw [Completion.comp_apply]
  exact hx (Completion.app y z)

theorem tran_mem_finTB_left {x : Completion} (hx : x ∈ finTB) (y : Completion) :
    eval .tran x y ∈ finTB := by
  rw [tran_eq_self_of_finTB hx y]
  exact hx

theorem subs_mem_finTB_left {x : Completion} (hx : x ∈ finTB) (y : Completion) :
    eval .subs x y ∈ finTB := by
  rw [subs_eq_self_of_finTB hx y]
  exact hx

theorem join_mem_finTB {x y : Completion} (hx : x ∈ finTB) (hy : y ∈ finTB) :
    x ⊔ y ∈ finTB := by
  intro z
  rw [sup_app]
  rcases hx z with hxz | hxz <;> rcases hy z with hyz | hyz
  · rw [hxz, hyz, sup_idem]; exact Or.inl rfl
  · rw [hxz, hyz, sup_eq_right.mpr (embed_bot_le _)]; exact Or.inr rfl
  · rw [hxz, hyz, sup_eq_left.mpr (embed_bot_le _)]; exact Or.inr rfl
  · rw [hxz, hyz, sup_idem]; exact Or.inr rfl

theorem app_i_mem_finTB {x : Completion} (hx : x ∈ finTB) :
    Completion.app I x ∈ finTB := by
  rw [Completion.identity_apply]
  exact hx

theorem app_k_mem_finTB {x : Completion} (hx : x ∈ topBotSet) :
    Completion.app K x ∈ finTB := by
  intro y
  rw [k_apply]
  exact hx

/-! ### Three-valued finite-range functions (`finSemi`) -/

theorem semi_mem_finSemi : T ∈ finSemi := by
  intro y
  rcases semi_values y with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

theorem false_mem_finSemi : Completion.app K I ∈ finSemi := by
  intro y
  rw [k_apply]
  exact Or.inr (Or.inl rfl)

theorem comp_mem_finSemi_left {x : Completion} (hx : x ∈ finSemi) (y : Completion) :
    Completion.comp x y ∈ finSemi := by
  intro z
  rw [Completion.comp_apply]
  exact hx (Completion.app y z)

theorem join_mem_finSemi {x y : Completion} (hx : x ∈ finSemi) (hy : y ∈ finSemi) :
    x ⊔ y ∈ finSemi := by
  intro z
  rw [sup_app]
  rcases hx z with hxz | hxz | hxz <;> rcases hy z with hyz | hyz | hyz
  · rw [hxz, hyz, sup_idem]; exact Or.inl rfl
  · rw [hxz, hyz, sup_eq_right.mpr (embed_bot_le _)]; exact Or.inr (Or.inl rfl)
  · rw [hxz, hyz, sup_eq_right.mpr (embed_bot_le _)]; exact Or.inr (Or.inr rfl)
  · rw [hxz, hyz, sup_eq_left.mpr (embed_bot_le _)]; exact Or.inr (Or.inl rfl)
  · rw [hxz, hyz, sup_idem]; exact Or.inr (Or.inl rfl)
  · rw [hxz, hyz, sup_eq_right.mpr (le_embed_top _)]; exact Or.inr (Or.inr rfl)
  · rw [hxz, hyz, sup_eq_left.mpr (embed_bot_le _)]; exact Or.inr (Or.inr rfl)
  · rw [hxz, hyz, sup_eq_left.mpr (le_embed_top _)]; exact Or.inr (Or.inr rfl)
  · rw [hxz, hyz, sup_idem]; exact Or.inr (Or.inr rfl)

theorem app_i_mem_finSemi {x : Completion} (hx : x ∈ finSemi) :
    Completion.app I x ∈ finSemi := by
  rw [Completion.identity_apply]
  exact hx

theorem app_k_mem_finSemi {x : Completion} (hx : x ∈ semiSet) :
    Completion.app K x ∈ finSemi := by
  intro y
  rw [k_apply]
  exact hx

theorem tran_mem_finSemi {x y : Completion} (hx : x ∈ finSemi) (hy : y ∈ semiSet) :
    eval .tran x y ∈ finSemi := by
  intro z
  rw [eval, tran_apply]
  rcases hx z with hxz | hxz | hxz
  · rw [hxz, bot_apply]; exact Or.inl rfl
  · rw [hxz, Completion.identity_apply]; exact hy
  · rw [hxz, top_apply]; exact Or.inr (Or.inr rfl)

/-! ### Probe-attained finite-range functions (`appProbe`) and `leftCollapse` -/

theorem leftErasers_app_subset_appProbe {A : Type} (gen : A → Completion) :
    leftErasers (algebra gen) .app ⊆ appProbe := by
  intro x hx y
  exact ⟨BOT, Or.inl rfl, hx y BOT⟩

theorem geDiv_subset_appProbe {x : Completion} (hx : D ≤ x) : x ∈ appProbe := by
  intro y
  rcases div_cases y with rfl | hy
  · exact ⟨BOT, Or.inl rfl, rfl⟩
  · have hxy : Completion.app x y = TOP :=
      le_antisymm (le_embed_top _) (by rw [← hy]; exact app_mono hx le_rfl)
    have hxtop : Completion.app x TOP = TOP :=
      le_antisymm (le_embed_top _) (hxy.ge.trans (app_mono le_rfl (le_embed_top y)))
    exact ⟨TOP, Or.inr (Or.inr rfl), hxy.trans hxtop.symm⟩

theorem div_mem_appProbe : D ∈ appProbe :=
  geDiv_subset_appProbe le_rfl

private theorem semi_bot : Completion.app T BOT = BOT := by
  rw [app_embed]
  exact congrArg embed ((TestingLogic.rawSemi_fixed_iff ⊥).mpr (Or.inl rfl))

private theorem semi_id : Completion.app T I = I := by
  rw [app_embed]
  exact congrArg embed ((TestingLogic.rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl)))

theorem semi_mem_appProbe : T ∈ appProbe := by
  intro y
  have htop : Completion.app T TOP = TOP := fixes_top semi_closed
  rcases semi_values y with h | h | h
  · exact ⟨I, Or.inr (Or.inl rfl), h.trans semi_id.symm⟩
  · exact ⟨TOP, Or.inr (Or.inr rfl), h.trans htop.symm⟩
  · exact ⟨BOT, Or.inl rfl, h.trans semi_bot.symm⟩

theorem comp_mem_appProbe_right (x : Completion) {y : Completion} (hy : y ∈ appProbe) :
    Completion.comp x y ∈ appProbe := by
  intro z
  obtain ⟨t, ht, hyt⟩ := hy z
  refine ⟨t, ht, ?_⟩
  rw [Completion.comp_apply, Completion.comp_apply, hyt]

theorem comp_mem_appProbe_of_geDiv {x : Completion} (hx : D ≤ x) (y : Completion) :
    Completion.comp x y ∈ appProbe := by
  intro z
  by_cases hybot : Completion.app y TOP = BOT
  · have hyz : Completion.app y z = BOT :=
      le_antisymm ((app_mono le_rfl (le_embed_top z)).trans_eq hybot) (embed_bot_le _)
    have hyb : Completion.app y BOT = BOT :=
      le_antisymm ((app_mono le_rfl (le_embed_top BOT)).trans_eq hybot) (embed_bot_le _)
    refine ⟨BOT, Or.inl rfl, ?_⟩
    rw [Completion.comp_apply, Completion.comp_apply, hyz, hyb]
  · have hdtop : Completion.app D (Completion.app y TOP) = TOP := by
      rcases div_cases (Completion.app y TOP) with h | h
      · exact (hybot h).elim
      · exact h
    have hxtop : Completion.app (Completion.comp x y) TOP = TOP := by
      rw [Completion.comp_apply]
      exact le_antisymm (le_embed_top _) (hdtop.ge.trans (app_mono hx le_rfl))
    rcases div_cases (Completion.app y z) with hzb | hzt
    · have hyb : Completion.app y BOT = BOT :=
        le_antisymm ((app_mono le_rfl (embed_bot_le z)).trans_eq hzb) (embed_bot_le _)
      refine ⟨BOT, Or.inl rfl, ?_⟩
      rw [Completion.comp_apply, Completion.comp_apply, hzb, hyb]
    · have hxz : Completion.app (Completion.comp x y) z = TOP := by
        rw [Completion.comp_apply]
        exact le_antisymm (le_embed_top _) (by rw [← hzt]; exact app_mono hx le_rfl)
      exact ⟨TOP, Or.inr (Or.inr rfl), hxz.trans hxtop.symm⟩

theorem app_i_mem_appProbe {x : Completion} (hx : x ∈ appProbe) :
    Completion.app I x ∈ appProbe := by
  rw [Completion.identity_apply]
  exact hx

theorem finSemi_subset_leftCollapse_app {A : Type} (gen : A → Completion) :
    finSemi ⊆ PredicateTable.leftCollapse (algebra gen) semiSet FiveOp.app :=
  fun _ hx => Or.inl hx

theorem appProbe_subset_leftCollapse_app {A : Type} (gen : A → Completion) :
    appProbe ⊆ PredicateTable.leftCollapse (algebra gen) semiSet FiveOp.app :=
  fun _ hx => Or.inr hx

theorem leftErasers_app_subset_leftCollapse_app {A : Type} (gen : A → Completion) :
    leftErasers (algebra gen) FiveOp.app ⊆ PredicateTable.leftCollapse (algebra gen) semiSet FiveOp.app :=
  PredicateTable.leftErasers_subset_leftCollapse semiSet_nonempty FiveOp.app

theorem app_i_mem_leftCollapse_app {A : Type} (gen : A → Completion) {x : Completion}
    (hx : x ∈ PredicateTable.leftCollapse (algebra gen) semiSet FiveOp.app) :
    Completion.app I x ∈ PredicateTable.leftCollapse (algebra gen) semiSet FiveOp.app := by
  rw [Completion.identity_apply]
  exact hx

/-! ### Non-erasure and disjointness for `DIV` and `SEMI` -/

theorem div_not_mem_leftErasers_app {A : Type} (gen : A → Completion) :
    D ∉ leftErasers (algebra gen) FiveOp.app := by
  intro h
  have hbt := h BOT TOP
  change Completion.app D BOT = Completion.app D TOP at hbt
  rw [div_bot] at hbt
  rcases div_cases TOP with htop | htop
  · exact bot_ne_top htop.symm
  · rw [htop] at hbt
    exact bot_ne_top hbt

theorem semi_not_mem_leftErasers_app {A : Type} (gen : A → Completion) :
    T ∉ leftErasers (algebra gen) FiveOp.app := by
  intro h
  have hbt := h BOT TOP
  change Completion.app T BOT = Completion.app T TOP at hbt
  have htop : Completion.app T TOP = TOP := fixes_top semi_closed
  rw [semi_bot, htop] at hbt
  exact bot_ne_top hbt

theorem semi_not_mem_leftErasers_tran {A : Type} (gen : A → Completion) :
    T ∉ leftErasers (algebra gen) FiveOp.tran := by
  intro h
  have hbt := congrArg (Completion.app · I) (h BOT TOP)
  change Completion.app (eval .tran T BOT) I = Completion.app (eval .tran T TOP) I at hbt
  rw [eval, eval, tran_apply, tran_apply, semi_id,
    Completion.identity_apply, Completion.identity_apply] at hbt
  exact bot_ne_top hbt

theorem div_ne_semi : D ≠ T := by
  intro h
  have h1 : Completion.app D I = Completion.app T I := congrArg (Completion.app · I) h
  rw [semi_id] at h1
  rcases div_cases I with hib | hit
  · have ht := congrArg (Completion.app · TOP) hib
    rw [Completion.identity_apply, bot_apply] at ht
    exact bot_ne_top ht.symm
  · rw [hit] at h1
    have hb := congrArg (Completion.app · BOT) h1
    rw [top_apply, Completion.identity_apply] at hb
    exact bot_ne_top hb.symm

end FiveOp

/-- Certified finite-range collapse bound for a five-operation predicate table
on `Hstar.Observation.Completion`: yields `BoundedEntropy` whenever the
combined collapse rate is `< 1`. -/
theorem FiveOp.certify_finite_collapse {A I : Type} (gen : A → Completion)
    (G : Grammar A FiveOp) (hp : Positive G)
    (T : PredicateTable (FiveOp.algebra gen) I) {v : I → ℝ} {N : ℕ}
    (hf : T.Floors G N v)
    (hbot : ∃ k, Builds (FiveOp.algebra gen) (embed (⊥ : Behavior)) k)
    (hid : ∃ k, Builds (FiveOp.algebra gen) (embed (Algebra.denote Term.identity)) k)
    (htop : ∃ k, Builds (FiveOp.algebra gen) (embed (Top.top : Behavior)) k)
    (l r : FiveOp → I)
    (hl_app : T.event (l .app) ⊆ PredicateTable.leftCollapse (FiveOp.algebra gen) FiveOp.semiSet .app)
    (hl_comp : T.event (l .comp) ⊆ leftErasers (FiveOp.algebra gen) .comp)
    (hl_tran : T.event (l .tran) ⊆ leftErasers (FiveOp.algebra gen) .tran)
    (hl_subs : T.event (l .subs) ⊆ leftErasers (FiveOp.algebra gen) .subs)
    (hl_join : T.event (l .join) ⊆ {embed (Top.top : Behavior)})
    (hr_app : T.event (r .app) ⊆ rightErasers (FiveOp.algebra gen) .app)
    (hr_comp : T.event (r .comp) ⊆ rightErasers (FiveOp.algebra gen) .comp)
    (hr_tran : T.event (r .tran) ⊆ rightErasers (FiveOp.algebra gen) .tran)
    (hr_subs : T.event (r .subs) ⊆ rightErasers (FiveOp.algebra gen) .subs)
    (hr_join : T.event (r .join) ⊆ {embed (Top.top : Behavior)})
    (hrate : PredicateTable.rate G l r v < 1) :
    BoundedEntropy G (FiveOp.algebra gen) := by
  have hreach : ∀ x ∈ FiveOp.semiSet, ∃ k, Builds (FiveOp.algebra gen) x k := by
    rintro x (rfl | rfl | rfl)
    · exact hbot
    · exact hid
    · exact htop
  refine hf.finite_collapse hp l r FiveOp.semiSet_finite hreach ?_ ?_ ?_ hrate
  · intro b
    cases b with
    | app => exact hl_app
    | comp => exact hl_comp.trans (PredicateTable.leftErasers_subset_leftCollapse FiveOp.semiSet_nonempty FiveOp.comp)
    | tran => exact hl_tran.trans (PredicateTable.leftErasers_subset_leftCollapse FiveOp.semiSet_nonempty FiveOp.tran)
    | subs => exact hl_subs.trans (PredicateTable.leftErasers_subset_leftCollapse FiveOp.semiSet_nonempty FiveOp.subs)
    | join =>
      intro x hx
      have hx' : x = embed (Top.top : Behavior) := hl_join hx
      subst hx'
      exact Or.inl fun y => by
        change embed (Top.top : Behavior) ⊔ y ∈ FiveOp.semiSet
        rw [sup_eq_left.mpr (le_embed_top y)]
        exact Or.inr (Or.inr rfl)
  · intro b
    cases b with
    | app => exact hr_app.trans (PredicateTable.rightErasers_subset_rightCollapse FiveOp.semiSet_nonempty FiveOp.app)
    | comp => exact hr_comp.trans (PredicateTable.rightErasers_subset_rightCollapse FiveOp.semiSet_nonempty FiveOp.comp)
    | tran => exact hr_tran.trans (PredicateTable.rightErasers_subset_rightCollapse FiveOp.semiSet_nonempty FiveOp.tran)
    | subs => exact hr_subs.trans (PredicateTable.rightErasers_subset_rightCollapse FiveOp.semiSet_nonempty FiveOp.subs)
    | join =>
      intro y hy
      have hy' : y = embed (Top.top : Behavior) := hr_join hy
      subst hy'
      exact Or.inl fun x => by
        change x ⊔ embed (Top.top : Behavior) ∈ FiveOp.semiSet
        rw [sup_eq_right.mpr (le_embed_top x)]
        exact Or.inr (Or.inr rfl)
  · intro b x y hx hy
    cases b with
    | app => exact (Set.notMem_empty y (FiveOp.rightErasers_app_eq_empty gen ▸ hr_app hy)).elim
    | comp => exact (Set.notMem_empty y (FiveOp.rightErasers_comp_eq_empty gen ▸ hr_comp hy)).elim
    | tran => exact (Set.notMem_empty y (FiveOp.rightErasers_tran_eq_empty gen ▸ hr_tran hy)).elim
    | subs => exact (Set.notMem_empty y (FiveOp.rightErasers_subs_eq_empty gen ▸ hr_subs hy)).elim
    | join =>
      have hy' : y = embed (Top.top : Behavior) := hr_join hy
      subst hy'
      change x ⊔ embed (Top.top : Behavior) ∈ FiveOp.semiSet
      rw [sup_eq_right.mpr (le_embed_top x)]
      exact Or.inr (Or.inr rfl)

end Hstar.Diffusion.Quadratic
