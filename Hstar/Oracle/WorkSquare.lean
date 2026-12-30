module

public import Hstar.Oracle.FoldPairDeletion
public import Hstar.Oracle.WorkExtension

/-! # A second interpretation for the signed calculus without separation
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
namespace Square
open Twin (Two act)

def read : Tag → Completion → Prop
  | .proof => Twin.meaning
  | .form => Twin.Form
  | .valid => fun p => Twin.Form p ∧ ∀ e, Twin.Holds p e
  | .strict => Tag.read .strict
  | .closure => Tag.read .closure
  | .unique => Tag.read .unique

def accepts : Claim → Prop
  | .yes k x => read k v(x)
  | .no k x => ¬ read k v(x)
  | .eq x y => v(x) = v(y)
  | .le x y => v(x) ≤ v(y)
  | .nle x y => ¬ v(x) ≤ v(y)

theorem opposite {p q : Claim} (i : Opposite p q) : accepts q ↔ ¬ accepts p := by
  cases i <;> simp [accepts]

def Model (s : Bundle) := ∀ c ∈ s, ∀ σ, (c σ).inputs.Forall accepts → accepts (c σ).output

theorem Model.append {s t : Bundle} (i : Model s) (j : Model t) :
    Model (s ++ t) := fun c h => (List.mem_append.mp h).elim (i c) (j c)

theorem sound {s p} (i : Model s) (d : Proves s p) : accepts p := by
  induction d with
  | refl => rfl
  | symm _ h => exact Eq.symm h
  | trans _ _ h j => exact Eq.trans h j
  | ap _ _ h j =>
    simp only [accepts,value_app]
    exact congrArg₂ app h j
  | yes _ _ h j | no _ _ h j =>
    simp only [accepts] at *
    rwa [← j]
  | le _ _ _ h j k | nle _ _ _ h j k =>
    simp only [accepts] at *
    rwa [← j,← k]
  | fire m σ _ h => exact i _ m σ (List.forall_iff_forall_mem.mpr h)
  | contra m σ j k _ _ _ n h =>
    apply (opposite j).mpr
    intro a
    apply (opposite k).mp n (i _ m σ ?_)
    refine List.forall_iff_forall_mem.mpr fun x l => ?_
    exact (eq_or_ne x _).elim (fun e => e.symm ▸ a) (h x l)

open Mixed
open Exchange (validOrbit)
open Loop.Ground (scott_decoder conversion)
def smaller (b : Bool) : Bundle := (FoldPair.without b).map raw

theorem reference (b : Bool) : Models Twin.meaning (FoldPair.without b) := by
  let l := library (FoldPair.core b Annihilator.collectRule)
  have valid : Models Twin.meaning (lift l) := by
    apply model_lift (a := LocalData.tags Delta.alphabet) (LocalData.evaluate validOrbit)
      (fun _ => rfl)
    · exact fun _ _ h => (conversion scott_decoder _ _).mpr h
    · intro c k
      have d := List.all_eq_true.mp (FoldPair.shape b).2.2.1 c (.tail _ k)
      simp only [FoldPair.small,Bool.and_eq_true,decide_eq_true_eq] at d
      exact d.1.2
    exact FoldPair.restore Twin.closed (fun _ => FoldPair.twin_project)
  intro c i
  have e := i
  rw [FoldPair.without,Leibniz.extend] at e
  rcases List.mem_append.mp e with m | m
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    intro σ _
    exact FoldPair.countermodel (.fire i σ (fun _ j => by cases j))
  rcases List.mem_cons.mp m with rfl | m
  · exact Twin.reflect_sound
  apply valid
  change c ∈ (Mixed.base ++ given Audit.Basis.law) ++
    (FoldPair.core b Annihilator.collectRule).map plain
  simp only [List.mem_append] at m ⊢
  tauto

theorem inject_iff (p : Mixed.Fact) : accepts (inject p) ↔ TrueIn Twin.meaning p := by
  cases p <;> rfl

theorem missing (b : Bool) : Model (smaller b) := by
  intro c m σ h
  obtain ⟨k,j,rfl⟩ := List.mem_map.mp m
  apply (inject_iff _).mpr (reference b _ j σ ?_)
  intro p hp
  exact (inject_iff _).mp (List.forall_iff_forall_mem.mp h _ (List.mem_map_of_mem hp))

theorem lost (b : Bool) {s : Bundle} (h : Model s) :
    ¬ Proves (smaller b ++ s) (target Twin.sentence) :=
  fun d => Twin.fails ((inject_iff Twin.goal).mp (sound ((missing b).append h) d))

end Square

end Hstar.Observation.Completion.Reflection.Work
