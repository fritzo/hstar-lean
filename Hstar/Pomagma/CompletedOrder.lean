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

theorem comp_self_of_le_identity {x : Completion} (hx : x ≤ I) : comp x x = x := by
  apply le_antisymm
  · exact (comp_mono hx le_rfl).trans (by approximate_completion; exact (Algebra.identity_comp _).le)
  · refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
    have hb : b.val ≤ Algebra.denote .identity := (embed_le_iff _ _).mp (b.property.trans hx)
    have hid : Algebra.comp b.val b.val = b.val := Behavior.comp_self_of_le_identity b.val hb
    rw [← hid, ← comp_embed]
    exact comp_mono b.property b.property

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

theorem j_eq_k_sup_falseSelector :
    embed (Algebra.denote Term.j) = K ⊔ embed Behavior.falseSelector := by
  rw [← embed_sup]
  congr 1
  apply Behavior.ext; intro x; apply Behavior.ext; intro y
  rw [Behavior.sup_app, Behavior.sup_app, Behavior.k_apply, Behavior.falseSelector_apply,
    Behavior.j_apply]

private theorem pureDet_ofTerm_b : PureDet (Code.ofTerm .b) := by
  dsimp only [Term.b, Code.ofTerm]; repeat constructor

private theorem pureDet_ofTerm_c : PureDet (Code.ofTerm .c) := by
  dsimp only [Term.c, Term.b, Code.ofTerm]; repeat constructor

private theorem pureDet_ofTerm_identity : PureDet (Code.ofTerm .identity) := by
  dsimp only [Term.identity, Code.ofTerm]; repeat constructor

private theorem pureDet_ofTerm_w : PureDet (Code.ofTerm .w) := by
  dsimp only [Term.w, Term.c, Term.b, Term.identity, Code.ofTerm]; repeat constructor

private theorem nondeterministic_j_pure :
    Behavior.app (Behavior.app (Algebra.denote .w) (Algebra.denote .identity))
      (Behavior.app (Behavior.app (Algebra.denote .j) Behavior.falseSelector)
        (Algebra.comp (Algebra.denote .k)
          (Behavior.app (Algebra.denote .w) (Algebra.denote .identity)))) = Top.top := by
  let wi : Behavior := Behavior.app (Algebra.denote .w) (Algebra.denote .identity)
  let t : Behavior := Algebra.comp (Algebra.denote .k) wi
  let u : Behavior := Behavior.falseSelector ⊔ t
  let z : Behavior := Behavior.app u u
  have hwi : ∀ y : Behavior, Behavior.app wi y = Behavior.app y y := fun y => by
    change Behavior.app (Behavior.app (Algebra.denote .w) (Algebra.denote .identity)) y = _
    rw [Behavior.copy_apply, Behavior.identity_apply]
  have ht : ∀ y : Behavior, Behavior.app t y = Behavior.app (Algebra.denote .k) (Behavior.app y y) :=
    fun y => by rw [Behavior.comp_apply, hwi]
  have hz : z = Algebra.denote .identity ⊔ Behavior.app (Algebra.denote .k) z := by
    change Behavior.app (Behavior.falseSelector ⊔ t) u = _
    rw [Behavior.sup_app, ht u]
    change Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote .identity)) u ⊔ _ = _
    rw [Behavior.k_apply]
  have hzbot : Behavior.app z ⊥ = z := by
    conv_lhs => rw [hz]
    rw [Behavior.sup_app, Behavior.identity_apply, Behavior.k_apply, bot_sup_eq]
  have hle : embed z ≤ app (app (embed z) BOT) BOT := by
    rw [app_embed, app_embed, hzbot, hzbot]
  have hne : ¬ embed z ≤ BOT := by
    intro hbot
    have hi : (Algebra.denote .identity : Behavior) ≤ ⊥ :=
      le_sup_left.trans (hz ▸ (embed_le_iff _ _).mp hbot)
    exact Behavior.bot_ne_top (le_antisymm bot_le (by
      have := Behavior.app_mono hi (le_refl (Top.top : Behavior))
      rwa [Behavior.identity_apply, Behavior.bot_apply] at this))
  have htop : embed z = TOP :=
    (double_bot hle).resolve_right hne
  have hgoal : Behavior.app wi (Behavior.app (Behavior.app (Algebra.denote .j) Behavior.falseSelector) t) = z := by
    rw [hwi, Behavior.j_apply]
  exact hgoal.trans (embedding.injective htop)

theorem deterministic_app {f x : Completion} (hf : Deterministic f) (hx : Deterministic x) :
    Deterministic (app f x) := by
  rcases hf with ⟨cf, hcf, hfc⟩
  rcases hx with ⟨cx, hcx, hxc⟩
  refine ⟨.app cf cx, .app hcf hcx, ?_⟩
  exact (app_mono hfc hxc).trans (app_embed (Behavior.ofCode cf) (Behavior.ofCode cx)).le

theorem not_deterministic_j : ¬ Deterministic (embed (Algebra.denote .j)) := by
  rintro ⟨cj, hcj, hjle⟩
  let cF : Code := .app .k (Code.ofTerm .identity)
  let cWI : Code := .app (Code.ofTerm .w) (Code.ofTerm .identity)
  let cT : Code := .app (.app (Code.ofTerm .b) .k) cWI
  let cAppF : Code := .app (.app (Code.ofTerm .c) (Code.ofTerm .identity)) cF
  let cAppT : Code := .app (.app (Code.ofTerm .c) (Code.ofTerm .identity)) cT
  let c : Code := .app (.app (Code.ofTerm .b) cWI) (.app (.app (Code.ofTerm .b) cAppT) cAppF)
  have hcF : PureDet cF := .app .k pureDet_ofTerm_identity
  have hcWI : PureDet cWI := .app pureDet_ofTerm_w pureDet_ofTerm_identity
  have hcT : PureDet cT := .app (.app pureDet_ofTerm_b .k) hcWI
  have hcAppF : PureDet cAppF := .app (.app pureDet_ofTerm_c pureDet_ofTerm_identity) hcF
  have hcAppT : PureDet cAppT := .app (.app pureDet_ofTerm_c pureDet_ofTerm_identity) hcT
  have hc : PureDet c := .app (.app pureDet_ofTerm_b hcWI) (.app (.app pureDet_ofTerm_b hcAppT) hcAppF)
  have htop : app (embed (Behavior.ofCode c)) (embed (Algebra.denote .j)) = TOP := by
    rw [app_embed]
    congr 1
    have hb (f g x : Behavior) :
        Behavior.app (Behavior.app (Behavior.app (Algebra.denote .b) f) g) x =
          Behavior.app f (Behavior.app g x) := Behavior.b_eval f g x
    have hof : Behavior.ofCode c =
        Behavior.app (Behavior.app (Algebra.denote .b)
          (Behavior.app (Algebra.denote .w) (Algebra.denote .identity)))
          (Behavior.app (Behavior.app (Algebra.denote .b)
            (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity))
              (Behavior.app (Behavior.app (Algebra.denote .b) (Algebra.denote .k))
                (Behavior.app (Algebra.denote .w) (Algebra.denote .identity)))))
            (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity))
              Behavior.falseSelector)) := by
      simp only [c, cAppT, cAppF, cT, cWI, cF, ← Behavior.app_ofCode, ← Behavior.denote_eq]
      rfl
    rw [hof, hb, hb, Behavior.tran_apply, Behavior.identity_apply,
      Behavior.tran_apply, Behavior.identity_apply]
    exact nondeterministic_j_pure
  exact (deterministic_not_top_le (deterministic_app ⟨c, hc, le_rfl⟩ ⟨cj, hcj, hjle⟩)) htop.ge

private theorem foldr_sup_app_left (cs : List Code) (cx : Code) :
    Behavior.app (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥) (Behavior.ofCode cx) =
      (cs.map (fun c => Code.app c cx)).foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ := by
  induction cs with
  | nil => simp only [List.foldr_nil, List.map_nil, Behavior.bot_apply]
  | cons c cs ih =>
    simp only [List.foldr_cons, List.map_cons, Behavior.sup_app, ih, Behavior.app_ofCode]

theorem finiteDet_app {f x : Completion} (hf : FiniteDet f) (hx : Deterministic x) :
    FiniteDet (app f x) := by
  rcases hf with ⟨cs, hcs, hfc⟩
  rcases hx with ⟨cx, hcx, hxc⟩
  refine ⟨cs.map (fun c => Code.app c cx), fun d hd => ?_, ?_⟩
  · rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
    exact .app (hcs c hc) hcx
  · calc app f x ≤ app (embed (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥))
          (embed (Behavior.ofCode cx)) := app_mono hfc hxc
      _ = embed (Behavior.app (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)
          (Behavior.ofCode cx)) := app_embed _ _
      _ = _ := by rw [foldr_sup_app_left]

private theorem foldr_sup_bin_left (op : Term) (hsup : ∀ a b y : Behavior,
    Behavior.app (Behavior.app (Algebra.denote op) (a ⊔ b)) y =
      Behavior.app (Behavior.app (Algebra.denote op) a) y ⊔
      Behavior.app (Behavior.app (Algebra.denote op) b) y)
    (hbot : ∀ y : Behavior, Behavior.app (Behavior.app (Algebra.denote op) ⊥) y = ⊥)
    (cs : List Code) (cx : Code) :
    Behavior.app (Behavior.app (Algebra.denote op)
        (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)) (Behavior.ofCode cx) =
      (cs.map (fun c => Code.app (Code.app (Code.ofTerm op) c) cx)).foldr
        (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ := by
  induction cs with
  | nil => simp only [List.foldr_nil, List.map_nil, hbot]
  | cons c cs ih =>
    simp only [List.foldr_cons, List.map_cons, hsup, ih, ← Behavior.app_ofCode, ← Behavior.denote_eq]

theorem finiteDet_comp {f x : Completion} (hf : FiniteDet f) (hx : Deterministic x) :
    FiniteDet (Completion.comp f x) := by
  rcases hf with ⟨cs, hcs, hfc⟩
  rcases hx with ⟨cx, hcx, hxc⟩
  refine ⟨cs.map (fun c => Code.app (Code.app (Code.ofTerm .b) c) cx), fun d hd => ?_, ?_⟩
  · rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
    exact .app (.app pureDet_ofTerm_b (hcs c hc)) hcx
  · have hsup (a b y : Behavior) :
        Behavior.app (Behavior.app (Algebra.denote .b) (a ⊔ b)) y =
          Behavior.app (Behavior.app (Algebra.denote .b) a) y ⊔
          Behavior.app (Behavior.app (Algebra.denote .b) b) y := by
      apply Behavior.ext; intro z
      rw [Behavior.sup_app, Behavior.b_eval, Behavior.b_eval, Behavior.b_eval, Behavior.sup_app]
    have hbot (y : Behavior) : Behavior.app (Behavior.app (Algebra.denote .b) ⊥) y = ⊥ := by
      apply Behavior.ext; intro z
      rw [Behavior.b_eval, Behavior.bot_apply, Behavior.bot_apply]
    calc Completion.comp f x ≤ Completion.comp
          (embed (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥))
          (embed (Behavior.ofCode cx)) := Completion.comp_mono hfc hxc
      _ = embed (Behavior.app (Behavior.app (Algebra.denote .b)
          (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)) (Behavior.ofCode cx)) := by
          rw [comp_embed]; rfl
      _ = _ := by rw [foldr_sup_bin_left .b hsup hbot]

theorem finiteDet_tran {f x : Completion} (hf : FiniteDet f) (hx : Deterministic x) :
    FiniteDet (app (app C f) x) := by
  rcases hf with ⟨cs, hcs, hfc⟩
  rcases hx with ⟨cx, hcx, hxc⟩
  refine ⟨cs.map (fun c => Code.app (Code.app (Code.ofTerm .c) c) cx), fun d hd => ?_, ?_⟩
  · rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
    exact .app (.app pureDet_ofTerm_c (hcs c hc)) hcx
  · have hsup (a b y : Behavior) :
        Behavior.app (Behavior.app (Algebra.denote .c) (a ⊔ b)) y =
          Behavior.app (Behavior.app (Algebra.denote .c) a) y ⊔
          Behavior.app (Behavior.app (Algebra.denote .c) b) y := by
      apply Behavior.ext; intro z
      rw [Behavior.sup_app, Behavior.tran_apply, Behavior.tran_apply, Behavior.tran_apply,
        Behavior.sup_app, Behavior.sup_app]
    have hbot (y : Behavior) : Behavior.app (Behavior.app (Algebra.denote .c) ⊥) y = ⊥ := by
      apply Behavior.ext; intro z
      rw [Behavior.tran_apply, Behavior.bot_apply, Behavior.bot_apply]
    calc app (app C f) x ≤ app (app C
          (embed (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)))
          (embed (Behavior.ofCode cx)) := app_mono (app_mono le_rfl hfc) hxc
      _ = embed (Behavior.app (Behavior.app (Algebra.denote .c)
          (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)) (Behavior.ofCode cx)) := by
          rw [app_embed, app_embed]
      _ = _ := by rw [foldr_sup_bin_left .c hsup hbot]

theorem finiteDet_subs {f x : Completion} (hf : FiniteDet f) (hx : Deterministic x) :
    FiniteDet (app (app S f) x) := by
  rcases hf with ⟨cs, hcs, hfc⟩
  rcases hx with ⟨cx, hcx, hxc⟩
  refine ⟨cs.map (fun c => Code.app (Code.app (Code.ofTerm .s) c) cx), fun d hd => ?_, ?_⟩
  · rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
    exact .app (.app .s (hcs c hc)) hcx
  · have hsup (a b y : Behavior) :
        Behavior.app (Behavior.app (Algebra.denote .s) (a ⊔ b)) y =
          Behavior.app (Behavior.app (Algebra.denote .s) a) y ⊔
          Behavior.app (Behavior.app (Algebra.denote .s) b) y := by
      apply Behavior.ext; intro z
      rw [Behavior.sup_app, Behavior.subs_apply, Behavior.subs_apply, Behavior.subs_apply,
        Behavior.sup_app, Behavior.sup_app]
    have hbot (y : Behavior) : Behavior.app (Behavior.app (Algebra.denote .s) ⊥) y = ⊥ := by
      apply Behavior.ext; intro z
      rw [Behavior.subs_apply, Behavior.bot_apply, Behavior.bot_apply]
    calc app (app S f) x ≤ app (app S
          (embed (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)))
          (embed (Behavior.ofCode cx)) := app_mono (app_mono le_rfl hfc) hxc
      _ = embed (Behavior.app (Behavior.app (Algebra.denote .s)
          (cs.foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥)) (Behavior.ofCode cx)) := by
          rw [app_embed, app_embed]
      _ = _ := by rw [foldr_sup_bin_left .s hsup hbot]

theorem finiteDet_app_of_additive {f x : Completion}
    (hadd : additive f) (hf : FiniteDet f) (hx : FiniteDet x) :
    FiniteDet (app f x) := by
  rcases hx with ⟨cs, hcs, hxc⟩
  refine finiteDet_mono ?_ (app_mono le_rfl hxc)
  clear hxc
  induction cs with
  | nil =>
    exact finiteDet_app hf deterministic_bot
  | cons c cs ih =>
    have hc : PureDet c := hcs c (by simp)
    have hcs' : ∀ d ∈ cs, PureDet d := fun d hd => hcs d (by simp [hd])
    rw [List.foldr_cons, embed_sup, hadd]
    exact finiteDet_sup (finiteDet_app hf ⟨c, hc, le_rfl⟩) (ih hcs')

theorem const_app_comp_k (f x : Completion) :
    ∃ value : Completion, app K value = app (comp K f) x :=
  ⟨app f x, (Completion.comp_apply K f x).symm⟩

theorem tran_subs_pair_comp_k_b (f g : Completion) :
    app (app C (app (app S (comp (embed (Algebra.denote Term.pair)) (comp K f))) g)) B =
      comp K f := by
  apply ext_app; intro e
  rw [tran_apply, subs_apply, Completion.comp_apply, Completion.comp_apply]
  have hpair (a b h : Completion) :
      app (app (app (embed (Algebra.denote Term.pair)) a) b) h = app (app h a) b := by
    approximate_completion
    exact Behavior.pair_apply _ _ _
  rw [hpair]
  apply ext_app; intro u
  change app (comp (app K (app f e)) (app g e)) u = app (app K (app f e)) u
  rw [Completion.comp_apply, k_apply, k_apply]

theorem comp_b_le_comp_k {f x : Completion} (h : comp B f ≤ comp K f) :
    app (app f x) TOP ≤ app (app f x) BOT := by
  have h1 := app_mono (app_mono (app_mono h (le_rfl : x ≤ x))
    (le_rfl : app K TOP ≤ app K TOP)) (le_rfl : BOT ≤ BOT)
  rw [Completion.comp_apply, Completion.comp_apply, k_apply] at h1
  change app (comp (app f x) (app K TOP)) BOT ≤ app (app f x) BOT at h1
  rwa [Completion.comp_apply, k_apply] at h1

theorem comp_k_le_comp_b {f x : Completion} (h : comp K f ≤ comp B f) :
    app (app f x) TOP ≤ app (app f x) BOT := by
  have h1 := app_mono (app_mono (app_mono h (le_rfl : x ≤ x))
    (le_rfl : BOT ≤ BOT)) (le_rfl : TOP ≤ TOP)
  rw [Completion.comp_apply, Completion.comp_apply, k_apply] at h1
  change app (app f x) TOP ≤ app (comp (app f x) BOT) TOP at h1
  rwa [Completion.comp_apply, bot_apply] at h1

theorem le_app_c {f : Completion} (h : f ≤ app C f) :
    app (app f TOP) BOT ≤ app (app f BOT) TOP := by
  have h1 := app_mono (app_mono h (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT)
  rwa [tran_apply] at h1

theorem app_c_le {f : Completion} (h : app C f ≤ f) :
    app (app f BOT) TOP ≤ app (app f TOP) BOT := by
  have h1 := app_mono (app_mono h (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT)
  rwa [tran_apply] at h1

theorem le_comp_c {f x : Completion} (h : f ≤ comp C f) :
    app (app (app f x) TOP) BOT ≤ app (app (app f x) BOT) TOP := by
  have h1 := app_mono (app_mono (app_mono h (le_rfl : x ≤ x))
    (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT)
  rwa [Completion.comp_apply, tran_apply] at h1

theorem comp_c_le {f x : Completion} (h : comp C f ≤ f) :
    app (app (app f x) BOT) TOP ≤ app (app (app f x) TOP) BOT := by
  have h1 := app_mono (app_mono (app_mono h (le_rfl : x ≤ x))
    (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT)
  rwa [Completion.comp_apply, tran_apply] at h1

end Hstar.Pomagma.Completed
