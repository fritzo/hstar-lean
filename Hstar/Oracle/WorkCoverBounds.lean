module

public import Hstar.Oracle.WorkCover
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.WorkDichotomy

/-! # Eliminate paired order witnesses by testing one endpoint
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Cover
open Shallow.Basis (hd_pair tl_pair push_at)

local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
def low := push BOT I
def high := push TOP I

theorem endpoints (e : Completion) :
    app v(low) e = pair bot e ∧ app v(high) e = pair top e := by
  simp only [low,high,Finite.value_push,push_at,DataTerms.value_bot,Merge.value_top,
    show v(I) = Completion.embed (Algebra.denote I) from rfl,identity_apply,bot_apply,top_apply,
    and_self]

theorem extremes (f : Term) (x e : Completion) :
    app v(f ◆ low) e ≤ app v(f) (pair x e) ∧ app v(f) (pair x e) ≤ app v(f ◆ high) e := by
  rw [value_comp,value_comp,comp_apply,comp_apply,(endpoints e).1,(endpoints e).2]
  exact ⟨app_mono le_rfl ((Shallow.pair_le_iff ..).mpr ⟨embed_bot_le _,le_rfl⟩),
    app_mono le_rfl ((Shallow.pair_le_iff ..).mpr ⟨le_embed_top _,le_rfl⟩)⟩

theorem lower (f g : Term) :
    (hit (order f (g ◆ second))).True ↔ v(f ◆ low) ≤ v(g) := by
  rw [read]
  constructor
  · intro h
    apply le_of_app_le
    intro e
    obtain ⟨x,d⟩ := h.2 e
    rw [order_at,value_comp,second_value,comp_apply,tl_pair] at d
    exact (extremes f x e).1.trans d
  intro h
  refine ⟨(order_form _ _).all,fun e => ⟨bot,?_⟩⟩
  have d := app_mono h (le_refl e)
  rw [value_comp,comp_apply,(endpoints e).1] at d
  rwa [order_at,value_comp,second_value,comp_apply,tl_pair]

theorem upper (f g : Term) :
    (hit (order (g ◆ second) f)).True ↔ v(g) ≤ v(f ◆ high) := by
  rw [read]
  constructor
  · intro h
    apply le_of_app_le
    intro e
    obtain ⟨x,d⟩ := h.2 e
    rw [order_at,value_comp,second_value,comp_apply,tl_pair] at d
    exact d.trans (extremes f x e).2
  intro h
  refine ⟨(order_form _ _).all,fun e => ⟨top,?_⟩⟩
  have d := app_mono h (le_refl e)
  rw [value_comp,comp_apply,(endpoints e).2] at d
  rwa [order_at,value_comp,second_value,comp_apply,tl_pair]

theorem vanish (f : Term) : (hit (zero f)).True ↔ v(f ◆ low) = v(BOT) := by
  rw [read,← valid_zero]
  constructor
  · intro h
    refine ⟨zero_form _,fun e => ?_⟩
    obtain ⟨x,d⟩ := h.2 e
    rw [zero_at] at d ⊢
    exact le_antisymm ((extremes f x e).1.trans_eq d) (embed_bot_le _)
  intro h
  refine ⟨(zero_form _).all,fun e => ⟨bot,?_⟩⟩
  have d := h.2 e
  rw [zero_at,value_comp,comp_apply,(endpoints e).1] at d
  rwa [zero_at]

theorem nonzero (f : Term) : (hit (positive f)).True ↔ ¬ (strict (f ◆ high)).True := by
  rw [read,← neg_zero_iff]
  constructor
  · intro h
    refine ⟨positive_form _,fun e => ?_⟩
    obtain ⟨x,d⟩ := h.2 e
    apply (positive_at (f ◆ high) e).mpr
    exact fun i => (positive_at f (pair x e)).mp d
      (le_antisymm ((extremes f x e).2.trans_eq i) (embed_bot_le _))
  intro h
  refine ⟨(positive_form _).all,fun e => ⟨top,?_⟩⟩
  have d := (positive_at (f ◆ high) e).mp (h.2 e)
  rw [value_comp,comp_apply,(endpoints e).2] at d
  exact (positive_at f _).mpr d

def bounds := both (fun f g => hit (order f (g ◆ second))) (fun f g => .le (f ◆ low) g) ++
  both (fun f g => hit (order (g ◆ second) f)) (fun f g => .le g (f ◆ high)) ++
  unary (fun f => hit (zero f)) (fun f => .eq (f ◆ low) BOT) ++
  unary (fun f => hit (positive f)) (fun f => .no .strict (f ◆ high))

theorem bounds_ok : Certified bounds :=
  (((certify_both lower).append (certify_both upper)).append (certify_unary vanish)).append
    (certify_unary nonzero)

end Cover

end Hstar.Observation.Completion.Reflection.Work
