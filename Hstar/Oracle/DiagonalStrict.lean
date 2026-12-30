module

public import Hstar.Oracle.DiagonalSelectors
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.UniqueRows

/-! # Replacing identity by non-bottom on the diagonal

Keep strictness and agreement on observations. This gives a comparison
exactly when each point admits a finite selector returning DIV there
and bottom elsewhere. DIV sends every non-bottom argument to TOP.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def StrictDetects (D : Completion → Prop) (s : Completion) :=
  (∀ x, D x → app (app s x) x ≠ BOT) ∧
  ∀ x y, D x → D y → app (app (app s x) y) BOT = BOT ∧
    comp (app (app s x) y) (app box x) = comp (app (app s x) y) (app box y)

variable {D : Completion → Prop} {s : Completion}

theorem Certified.strict (h : Certified D s) : StrictDetects D s :=
  ⟨fun _ hx e => (h.detects _ _ hx hx).mp e rfl,h.2⟩

theorem StrictDetects.detects (h : StrictDetects D s) : Detects D s := by
  intro x y i j
  refine ⟨by rintro e rfl; exact h.1 x i e,fun n => ?_⟩
  obtain ⟨b,e⟩ := h.2 x y i j
  by_cases l : x ≤ y
  · exact zero b e.symm (fun r => n (le_antisymm l r))
  exact zero b e l

theorem div_live : DIV ≠ BOT := by
  intro h
  have e : app DIV TOP = TOP := (app_embed _ _).trans (congrArg embed Behavior.div_top)
  rw [h,bot_apply] at e
  exact Behavior.bot_ne_top (embedding.injective e)

theorem gate {p : Completion} (h : app p BOT = BOT) (n : p ≠ BOT) : comp p DIV = DIV := by
  apply ext_app
  intro x
  rw [comp_apply]
  by_cases e : x = BOT
  · rw [e,app_embed,Behavior.div_bot,h]
  rw [Kernel.nonzero e,DataPrograms.open_gate h n]

theorem div_gate : comp DIV DIV = DIV :=
  gate ((app_embed _ _).trans (congrArg embed Behavior.div_bot)) div_live

theorem zero_left (p : Completion) : comp BOT p = BOT := by
  apply ext_app
  intro x
  rw [comp_apply,bot_apply,bot_apply]

theorem zero_right : comp DIV BOT = BOT := by
  apply ext_app
  intro x
  rw [comp_apply,bot_apply,app_embed,Behavior.div_bot]

theorem strict_of_div
    (h : ∀ x, D x → app (app s x) x = DIV ∧ ∀ y, D y → y ≠ x → app (app s x) y = BOT) :
    StrictDetects D s := by
  refine ⟨fun x hx => (h x hx).1.symm ▸ div_live,?_⟩
  intro x y i j
  by_cases e : y = x
  · rw [e,(h x i).1,app_embed,Behavior.div_bot]
    exact ⟨rfl,rfl⟩
  rw [(h x i).2 _ j e,bot_apply,zero_left,zero_left]
  exact ⟨rfl,rfl⟩

def twice (p : Term) := shift p ◆ Term.b ◆ p

theorem twice_at (p : Term) (x y : Completion) :
    app (app (value (twice p)) x) y =
      comp (app (value p) x) (app (value p) y) := by
  rw [twice,value_comp,value_comp,comp_apply,comp_apply,shift,value_app,value_app]
  exact Orbit.shift_at ..

theorem selector_of_strict {p x : Completion} (u : app p x ≠ BOT) (d : app (app p x) BOT = BOT)
    (z : ∀ y, D y → y ≠ x → app p y = BOT) :
    ∃ t, app (value t) x = DIV ∧ ∀ y, D y → y ≠ x → app (value t) y = BOT := by
  obtain ⟨b,l⟩ := live_below u
  let t := ClosedLambda.termOf b.val
  have e (y : Completion) :
      app (value (shift Term.div ◆ t)) y = comp (app (embed b.val) y) DIV := by
    have v : value t = embed b.val := by
      dsimp only [t]
      rw [value,ClosedLambda.denote_termOf]
    rw [value_comp,comp_apply,v,shift,value_app,value_app]
    exact tran_apply ..
  refine ⟨shift Term.div ◆ t,?_,fun y j ne => ?_⟩
  · rw [e]
    exact gate (le_antisymm ((app_mono (app_mono b.property le_rfl) le_rfl).trans_eq d)
      (embed_bot_le _)) l
  rw [e,le_antisymm ((app_mono b.property le_rfl).trans_eq (z y j ne))
    (embed_bot_le _),zero_left]

theorem strict_iff_selectors :
    (∃ s, StrictDetects D s) ↔
      ∀ x, D x → ∃ p, app (value p) x = DIV ∧ ∀ y, D y → y ≠ x → app (value p) y = BOT := by
  constructor
  · rintro ⟨s,h⟩ x i
    exact selector_of_strict (h.1 x i) (h.2 _ _ i i).1
      fun _ j ne => (h.detects _ _ i j).mpr ne.symm
  intro h
  choose p on off using fun x : {x // D x} => h x.val x.property
  refine ⟨⨆ i, value (twice (p i)),strict_of_div fun x hx => ?_⟩
  have at_x (y : Completion) :
      app (app (⨆ i, value (twice (p i))) x) y = comp DIV (app (value (p ⟨x,hx⟩)) y) := by
    simp only [iSup_app_left,twice_at]
    refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le ⟨x,hx⟩ ?_)
    · by_cases e : (⟨x,hx⟩ : {x // D x}) = i
      · subst i
        rw [on]
      rw [off i x hx (fun d => e (Subtype.ext d)),zero_left]
      exact embed_bot_le _
    rw [on]
  exact ⟨by rw [at_x,on,div_gate],fun y hy n => by rw [at_x,off _ _ hy n,zero_right]⟩

private theorem selector_of_missing {p x : Completion} (u : app p x ≠ BOT)
    (z : ∀ y, D y → y ≠ x → app p y = BOT) (args : List Code)
    (m : args ∉ (app p x).carrier) :
    ∃ t, app (value t) x = DIV ∧ ∀ y, D y → y ≠ x → app (value t) y = BOT := by
  induction args generalizing p with
  | nil =>
    exfalso
    apply u
    refine le_antisymm (fun l hl => ?_) (embed_bot_le _)
    obtain ⟨b,w,h⟩ := (app p x).covered hl
    apply False.elim
    apply m
    apply h
    induction b using Quotient.inductionOn with
    | h t => exact (Observation.probe_nil t).mpr (Observation.Probe.converges w)
  | cons c cs ih =>
    by_cases d : app (app p x) BOT = BOT
    · exact selector_of_strict u d z
    apply ih (p := comp (app box BOT) p)
    · rw [comp_apply,box_at]
      exact d
    · intro y i ne
      rw [comp_apply,box_at,z y i ne,bot_apply]
    rw [comp_apply,box_at]
    intro w
    have a := app_mono (le_refl (app p x)) (embed_bot_le (embed (Behavior.ofCode c))) w
    rw [app_left,mem_iSup] at a
    obtain ⟨b,e⟩ := a
    exact m (b.property ((Behavior.mem_traces_app _ _ _).mp e))

/-- Between isolation and certification lies the ability to isolate each
point by an observation with a non-extreme value there. -/
theorem strict_iff_isolation :
    (∃ s, StrictDetects D s) ↔
      ∀ x, D x → ∃ p, app p x ≠ TOP ∧ ∀ y, D y → (app p y = BOT ↔ y ≠ x) := by
  rw [strict_iff_selectors]
  constructor
  · intro h x i
    obtain ⟨p,e,z⟩ := h x i
    refine ⟨value p,?_,fun y j => ⟨?_,z y j⟩⟩
    · rw [e]
      intro w
      have v : app DIV BOT = BOT := (app_embed _ _).trans (congrArg embed Behavior.div_bot)
      rw [w,top_apply] at v
      exact Behavior.bot_ne_top (embedding.injective v.symm)
    rintro w rfl
    exact div_live (e.symm.trans w)
  intro h x i
  obtain ⟨p,t,e⟩ := h x i
  have a : ∃ args, args ∉ (app p x).carrier := by
    by_contra! u
    exact t (le_antisymm (le_embed_top _) (fun args _ => u args))
  obtain ⟨args,m⟩ := a
  exact selector_of_missing (fun w => (e _ i).mp w rfl)
    (fun _ j => (e _ j).mpr) args m

end Hstar.Observation.Completion.Diagonal
