module

public import Hstar.A.CompletedPairs
public import Hstar.Pomagma.Completed
import Hstar.AdjointPairs
import Hstar.Div
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.Rules

/-! # Admissibility and strictness rules on the observation completion -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation
open Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
local notation "D" => embed Behavior.div
local notation "A" => embed Behavior.aConstructor

theorem closed_join {x y : Completion} (hx : Closed x) (hy : Closed y) : Closed (x ⊔ y) := by
  rw [← j_apply]
  exact closed_app (closed_app (closed_embed _) hx) hy

theorem embed_eq (x y : Behavior) : embed x = embed y ↔ x = y :=
  embedding.injective.eq_iff

theorem not_top_bot : ¬ TOP ≤ BOT :=
  fun h => Behavior.bot_ne_top (le_antisymm _root_.bot_le ((embed_le_iff _ _).mp h))

theorem comp_embed (x y : Behavior) : comp (embed x) (embed y) = embed (Algebra.comp x y) := by
  rw [comp, app_embed, app_embed]
  rfl

theorem skjDefinable_comp {f g : Completion} (hf : SKJDefinable f) (hg : SKJDefinable g) :
    SKJDefinable (comp f g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨Algebra.comp a b, (comp_embed a b).symm⟩

theorem admissible_below {r s : Completion} (h : comp r s ≤ I) {a b : Behavior}
    (hr : embed a ≤ r) (hs : embed b ≤ s) : Algebra.Admissible a b :=
  (embed_le_iff _ _).mp ((comp_embed a b).ge.trans ((comp_mono hr hs).trans h))

theorem retraction_bot {r : Completion} (h : comp r TOP ≤ I) : r = BOT := by
  refine le_antisymm ((iSup_embed_below _).ge.trans (iSup_le fun a => ?_)) (embed_bot_le _)
  exact (embed_le_iff _ _).mpr (Behavior.retraction_eq_bot_of_section_top _
    (admissible_below h a.property le_rfl)).le

theorem retraction_box {r : Completion} (h : comp r K ≤ I) :
    r ≤ app (embed (Algebra.denote .box)) TOP := by
  rw [app_embed]
  refine (iSup_embed_below _).ge.trans (iSup_le fun a => (embed_le_iff _ _).mpr ?_)
  exact Behavior.retraction_le_box_top_of_section_k _ (admissible_below h a.property le_rfl)

theorem strict {r s : Completion} (h : comp r s ≤ I) : app r BOT = BOT := by
  have hh := app_mono h (le_refl BOT)
  rw [Completion.comp_apply, Completion.identity_apply] at hh
  exact le_antisymm ((app_mono le_rfl (embed_bot_le _)).trans hh) (embed_bot_le _)

theorem pair_bound {r s : Completion} (h : comp r s ≤ I) :
    app (app C (app (app C I) r)) s ≤ A := by
  approximate_completion
  rename_i i
  exact Behavior.tran_tran_identity_le_aConstructor _ _
    (admissible_below h (i r).property (i s).property)

theorem div_section {s : Completion} (h : comp D s ≤ I) : s ≤ BOT := by
  refine (iSup_embed_below _).ge.trans (iSup_le fun b => (embed_le_iff _ _).mpr ?_)
  exact Behavior.div_section_le_bot _ (admissible_below h le_rfl b.property)

theorem le_div {f : Completion} (h : app f BOT ≤ BOT) : f ≤ D := by
  refine (iSup_embed_below _).ge.trans (iSup_le fun b => (embed_le_iff _ _).mpr ?_)
  exact (Behavior.le_div_iff_strict _).mpr (le_antisymm
    ((embed_le_iff _ _).mp ((embed_app_le b.property le_rfl).trans h)) _root_.bot_le)

theorem div_bot : app D BOT = BOT := by rw [app_embed, Behavior.div_bot]

theorem div_cases (x : Completion) : x = BOT ∨ app D x = TOP := by
  by_cases h : ∀ b : Below x, b.val = ⊥
  · exact Or.inl (le_antisymm ((iSup_embed_below x).ge.trans
      (iSup_le fun b => by rw [h b])) (embed_bot_le _))
  push Not at h
  obtain ⟨b, hb⟩ := h
  right
  refine le_antisymm (le_embed_top _) ?_
  rcases Behavior.div_range b.val with he | he
  · exact (hb (le_antisymm ((Behavior.le_div _).trans_eq he) _root_.bot_le)).elim
  · exact (congrArg embed he).ge.trans (embed_app_le le_rfl b.property)

theorem div_comp_cases (t : Completion) : app t BOT ≤ BOT ∨ comp D t = TOP := by
  rcases div_cases (app t BOT) with h | h
  · exact Or.inl h.le
  · right
    apply le_antisymm (le_embed_top _)
    apply top_of_bot
    rw [Completion.comp_apply, h]

theorem div_cover {f g : Completion} (hb : app f BOT ≤ app g BOT) (ht : app f TOP ≤ app g TOP) :
    comp f D ≤ comp g D := by
  apply le_of_app_le
  intro x
  rw [Completion.comp_apply, Completion.comp_apply]
  rcases div_cases x with rfl | h
  · rwa [div_bot]
  · rwa [h]

theorem div_sandwich {t f : Completion} (ht : t ≤ f) (hf : f ≤ D) (he : comp D t = D) :
    comp D f = D := by
  have hd : comp D D = D := by
    rw [comp_embed]
    exact congrArg embed (Behavior.ext fun x => (Behavior.comp_apply _ _ x).trans (Behavior.div_idempotent x))
  exact le_antisymm ((comp_mono le_rfl hf).trans_eq hd) (he.ge.trans (comp_mono le_rfl ht))

theorem strict_subs {f g : Completion} (hf : f ≤ D) (hg : D ≤ g) :
    app (app S f) g = app (app C f) TOP := by
  apply ext_app
  intro x
  rw [subs_apply, tran_apply]
  rcases div_cases x with rfl | h
  · have he := le_antisymm ((app_mono hf le_rfl).trans_eq div_bot) (embed_bot_le _)
    rw [he, bot_apply, bot_apply]
  · rw [le_antisymm (le_embed_top (app g x)) (h.ge.trans (app_mono hg le_rfl))]

theorem closure_B {f : Completion} (x : Completion) (hf : B ≤ f) :
    app x BOT ≤ BOT ∨ app (app V f) x = TOP := by
  by_cases h : app x BOT ≤ BOT
  · exact Or.inl h
  right
  obtain ⟨b, hb⟩ : ∃ b : Below x, ¬ Behavior.app b.val ⊥ ≤ ⊥ := by
    by_contra! he
    apply h
    rw [app_left]
    exact iSup_le fun b => (embed_le_iff _ _).mpr (he b)
  refine le_antisymm (le_embed_top _) ?_
  have he := Behavior.closure_ge_b_eq_top _ _ le_rfl hb
  exact (congrArg embed he).ge.trans (embed_app_le (embed_app_le le_rfl hf) b.property)

theorem intersection_B {f : Completion} (x : Completion) (hf : B ≤ f) :
    app x BOT ≤ BOT ∨ app (app C (app P f)) x = TOP := by
  by_cases h : app x BOT ≤ BOT
  · exact Or.inl h
  right
  apply ext_app
  intro z
  rw [tran_apply, top_apply, intersection_apply]
  exact (closure_B x (hf.trans (le_sup_left : f ≤ f ⊔ z))).resolve_left h

theorem isNormal_of_isNormalOp_comp {p f : Completion} (hp : isNormalOp p) (hf : isNormal f) :
    isNormal (Completion.comp p f) := by
  rcases hp with ⟨pb, hnp, rfl⟩
  rcases hf with ⟨fb, hnf, rfl⟩
  exact ⟨_, Oracle.PureNormal.isNormalOp_comp hnp hnf, (comp_embed _ _).symm⟩

theorem isNormalHole_open {f : Completion} (hf : isNormalCps f) :
    isNormalHole
      (Completion.comp (app (embed (Algebra.denote .b)) f)
        (Completion.comp (embed (Behavior.app (Algebra.denote .c) (Algebra.denote .b)))
          (embed (Algebra.denote .box)))) := by
  rcases hf with ⟨fb, hnf, rfl⟩
  have hbox : (Algebra.denote .box : Behavior) =
      Behavior.app (Algebra.denote .c) (Algebra.denote .identity) := by
    apply Behavior.ext; intro x; apply Behavior.ext; intro y
    change Behavior.app (Behavior.box x) y = _
    rw [Behavior.box_apply, Behavior.tran_apply, Behavior.identity_apply]
  refine ⟨_, Oracle.PureNormal.isNormalHole_open hnf, ?_⟩
  rw [Completion.app_embed, comp_embed, comp_embed, hbox]

theorem isNormalHole_lam {h : Completion} (hh : isNormalHole h) :
    isNormalHole (Completion.comp (embed (Algebra.denote .c)) (app (embed (Algebra.denote .b)) h)) := by
  rcases hh with ⟨hb, hnh, rfl⟩
  refine ⟨_, Oracle.PureNormal.isNormalHole_lam hnh, ?_⟩
  rw [Completion.app_embed, comp_embed]

end Hstar.Pomagma.Completed
