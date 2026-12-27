module

import Hstar.TopSequential
import Hstar.CombinatorEquations
public import Hstar.AffineData.Basis
public import Hstar.TestableList
import Hstar.AffineData

/-!
# An obstruction to computing with extensive operations

Replacing every extensive operation by identity gives a lower bound. To
extract a Boolean decision from this bound we need a terminating affine
representative, so we distinguish the basis without BOT.
-/

@[expose] public section

namespace Hstar.AffineData

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)
local notation "bits" => encodeList bool
local infixl:70 " ⬝ " => Behavior.app

/-- The weight pays for head steps, including the application created by B. -/
inductive AffineTotal : Nat → Behavior → Prop
  | top : AffineTotal 0 TOP
  | b : AffineTotal 2 B
  | c : AffineTotal 1 C
  | k : AffineTotal 1 K
  | i : AffineTotal 1 I
  | ap {m n f x} : AffineTotal m f → AffineTotal n x → AffineTotal (m + n + 1) (f ⬝ x)

private inductive Pending : Nat → (Behavior → Prop) → Prop
  | nil : Pending 0 (fun f => f ≠ BOT)
  | push {m n x p} : AffineTotal m x → Pending n p → Pending (m + n) (fun f => p (f ⬝ x))

private theorem Pending.pop {n p} (s : Pending n p) :
    ∃ m r x q, AffineTotal m x ∧ Pending r q ∧ n = m + r ∧ ∀ f, q (f ⬝ x) → p f := by
  cases s with
  | push a t => exact ⟨_, _, _, _, a, t, rfl, fun _ h => h⟩
  | nil => exact ⟨_, _, _, _, .top, .nil, rfl, fun _ h e => h (by rw [e, bot_apply])⟩

private theorem Pending.top {n p} (s : Pending n p) : p TOP := by
  induction s with
  | nil => exact _root_.top_ne_bot
  | push _ _ ih => simpa only [top_apply] using ih

private theorem live {m n f p} (u : AffineTotal m f) (s : Pending n p) : p f := by
  cases u with
  | top => exact s.top
  | ap g a =>
    have ha := live g (.push a s)
    exact ha
  | i =>
    obtain ⟨_, _, _, _, a, t, rfl, h⟩ := s.pop
    apply h
    rw [Observation.Behavior.identity_apply]
    have ha := live a t
    exact ha
  | k =>
    obtain ⟨_, _, _, _, a, t, rfl, h⟩ := s.pop
    obtain ⟨_, _, _, _, _, v, rfl, j⟩ := t.pop
    apply h
    apply j
    rw [k_apply]
    have ha := live a v
    exact ha
  | b =>
    obtain ⟨_, _, _, _, g, t, rfl, h⟩ := s.pop
    obtain ⟨_, _, _, _, d, v, rfl, j⟩ := t.pop
    obtain ⟨_, _, _, _, a, w, rfl, l⟩ := v.pop
    apply h
    apply j
    apply l
    rw [b_eval]
    have ha := live g (.push (.ap d a) w)
    exact ha
  | c =>
    obtain ⟨_, _, _, _, g, t, rfl, h⟩ := s.pop
    obtain ⟨_, _, _, _, d, v, rfl, j⟩ := t.pop
    obtain ⟨_, _, _, _, a, w, rfl, l⟩ := v.pop
    apply h
    apply j
    apply l
    rw [tran_apply]
    have ha := live g (.push a (.push d w))
    exact ha
termination_by m + n
decreasing_by all_goals omega

theorem AffineTotal.ne_bot {m f} (h : AffineTotal m f) : f ≠ BOT := by
  have hn := live h .nil
  exact hn

theorem AffineTotal.affine {m f} (h : AffineTotal m f) : Affine f := by
  induction h with
  | b => exact affineB
  | c => exact affineC
  | k => exact affineK
  | i => exact affineI
  | top => exact affineTop
  | ap _ _ hf hx => exact hf.ap hx

/-- A lower bound built without BOT, with no restriction on the upper term. -/
def HasAffineLower (f : Behavior) : Prop := ∃ m g, AffineTotal m g ∧ g ≤ f

namespace HasAffineLower

theorem of_total {m f} (h : AffineTotal m f) : HasAffineLower f := ⟨_, _, h, le_rfl⟩

theorem mono {f g} (h : HasAffineLower f) (le : f ≤ g) : HasAffineLower g := by
  obtain ⟨m, a, u, ha⟩ := h
  exact ⟨m, a, u, ha.trans le⟩

theorem ap {f x} (hf : HasAffineLower f) (hx : HasAffineLower x) : HasAffineLower (f ⬝ x) := by
  obtain ⟨_, _, u, hu⟩ := hf
  obtain ⟨_, _, v, hv⟩ := hx
  exact ⟨_, _, u.ap v, app_mono hu hv⟩

theorem extensive {f : Behavior} (h : ∀ x, x ≤ f ⬝ x) : HasAffineLower f :=
  (of_total .i).mono (le_of_app_le fun x => (Observation.Behavior.identity_apply x).trans_le (h x))

theorem of_closure {f} (h : TypeConstruction.IsClosure f) : HasAffineLower f :=
  extensive h.extensive

theorem join : HasAffineLower (Algebra.denote .j) := (of_total .k).mono k_le_join

end HasAffineLower

private theorem AffineTotal.boxed {m x} (h : AffineTotal m x) :
    AffineTotal (1 + 1 + 1 + m + 1) (box x) :=
  (.ap (.ap .c .i) h)

theorem AffineTotal.paired {m n x y} (h : AffineTotal m x) (g : AffineTotal n y) :
    ∃ k, AffineTotal k (Algebra.pair x y) := by
  have e : Algebra.pair x y = C ⬝ box x ⬝ y := by
    apply Observation.Behavior.ext
    intro f
    rw [Observation.Behavior.pair_apply, tran_apply, box_apply]
  rw [e]
  exact ⟨_, .ap (.ap .c h.boxed) g⟩

theorem HasAffineLower.a : HasAffineLower aConstructor := by
  obtain ⟨_, h⟩ := AffineTotal.i.paired .i
  exact (of_total h).mono (pair_le_aConstructor Algebra.admissible_identity)

theorem total_bits (xs : List Bool) : ∃ m, AffineTotal m (bits xs) := by
  induction xs with
  | nil => exact ⟨_, .k⟩
  | cons b bs ih =>
    obtain ⟨_, h⟩ := ih
    have hb : ∃ n, AffineTotal n (bool.encode b) := by
      cases b
      · exact ⟨_, .ap .k .i⟩
      · exact ⟨_, .k⟩
    obtain ⟨_, u⟩ := hb
    obtain ⟨_, v⟩ := u.paired h
    have e (x : Behavior) : inr x = K ⬝ box x := by
      apply Observation.Behavior.ext
      intro a
      apply Observation.Behavior.ext
      intro c
      rw [inr_apply, k_apply, box_apply]
    rw [encodeList, e]
    exact ⟨_, .ap .k v.boxed⟩

/-- A nonbottom approximation to false must still respond to its second argument. -/
theorem responds_of_le_false {f : Behavior} (hf : f ≠ BOT) (le : f ≤ falseSelector) :
    f ⬝ BOT ⬝ TOP ≠ BOT := by
  have h : f ⬝ TOP ⬝ BOT = BOT := by
    apply le_bot_iff.mp
    exact (app_mono (app_mono le le_rfl) le_rfl).trans_eq (falseSelector_apply _ _)
  have h' : f ⬝ BOT ⬝ BOT = BOT :=
    le_bot_iff.mp ((app_mono (app_mono le le_rfl) le_rfl).trans_eq (falseSelector_apply _ _))
  intro he
  rcases top_sequential f TOP TOP BOT BOT TOP TOP (.inr rfl) (.inr rfl)
      (app_top_ne_bot (app_top_ne_bot (app_top_ne_bot (app_top_ne_bot hf)))) with hn | hl | hr
  · apply hn
    simp only [applyList, h', bot_apply]
  · have ht := hl.2
    simp only [applyList, h, bot_apply] at ht
    exact _root_.bot_ne_top ht
  · have ht := hr.2
    simp only [applyList, he, bot_apply] at ht
    exact _root_.bot_ne_top ht

namespace HasAffineLower

/-- No two extensions of a sufficiently long all-true prefix can force
opposite selectors. Partial or ambiguous answers need not coincide. -/
theorem no_split {f : Behavior} (hf : HasAffineLower f) :
    ∃ d, ∀ xs ys : List Bool,
      f ⬝ bits (List.replicate d true ++ xs) ≤ K →
      f ⬝ bits (List.replicate d true ++ ys) ≤ falseSelector → False := by
  obtain ⟨_, g, u, hu⟩ := hf
  obtain ⟨_, v⟩ := u.affine
  obtain ⟨d, hd⟩ := bounded_lookahead (((v.ap .hole).ap .bot).ap .top) (by decide)
  refine ⟨d, fun xs ys hx hy => ?_⟩
  obtain ⟨_, w⟩ := total_bits (List.replicate d true ++ ys)
  apply responds_of_le_false (u.ap w).ne_bot ((app_mono hu le_rfl).trans hy)
  apply (hd xs ys).mp
  apply le_bot_iff.mp
  exact (app_mono (app_mono ((app_mono hu le_rfl).trans hx) le_rfl) le_rfl).trans_eq
    (k_apply BOT TOP)

/-- Even the first output bit cannot distinguish the two cases required
by ascending sort. This applies to arbitrary application trees by `ap`. -/
theorem no_sort {f : Behavior} (hf : HasAffineLower f)
    (allTrue : ∀ d, f ⬝ bits (List.replicate d true ++ [true]) =
      bits (true :: List.replicate d true))
    (lastFalse : ∀ d, f ⬝ bits (List.replicate d true ++ [false]) =
      bits (false :: List.replicate d true)) : False := by
  have hc := of_total .c
  have hk := of_total .k
  obtain ⟨d, hd⟩ := ((hc.ap ((hc.ap ((hc.ap hf).ap hk)).ap (of_total .i))).ap hk).no_split
  apply hd [true] [false]
  · rw [tran_apply, tran_apply, tran_apply, allTrue, encodeList, inr_apply,
      Observation.Behavior.identity_apply, Observation.Behavior.pair_apply, k_apply]
    exact le_rfl
  · rw [tran_apply, tran_apply, tran_apply, lastFalse, encodeList, inr_apply,
      Observation.Behavior.identity_apply, Observation.Behavior.pair_apply, k_apply]
    exact le_rfl

end HasAffineLower
end Hstar.AffineData
