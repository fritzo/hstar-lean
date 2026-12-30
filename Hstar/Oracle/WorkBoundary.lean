module

public import Hstar.Oracle.WorkComponent
public import Hstar.Oracle.WorkOrbit

/-! # An entire language of native bridges fails to replace separation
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

def Preserved (s : Bundle) :=
  ∀ c ∈ s, ∀ σ, (c σ).inputs.Forall Agree ∧ Agree (c σ).output

theorem Preserved.model {s : Bundle} (h : Preserved s) (v : Certified s) : Model s := by
  intro c j σ i
  have k := h c j σ
  apply k.2.mpr (v c j σ ?_)
  exact List.forall_iff_forall_mem.mpr fun p m =>
    (List.forall_iff_forall_mem.mp k.1 p m).mp (List.forall_iff_forall_mem.mp i p m)

theorem Preserved.append {s t : Bundle} (i : Preserved s) (j : Preserved t) :
    Preserved (s ++ t) := fun c h => (List.mem_append.mp h).elim (i c) (j c)

theorem Preserved.both {p q : Term → Term → Claim}
    (a : ∀ x y, Agree (p x y)) (b : ∀ x y, Agree (q x y)) :
    Preserved (Work.both p q) := by
  intro c i σ
  simp only [Work.both,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl
  · exact ⟨a _ _,b _ _⟩
  exact ⟨b _ _,a _ _⟩

def bridges := equality ++ positiveOrder ++ signedOrder ++ constantOrder ++ zeros ++ nonzeros ++
  orbitEquality ++ orbitOrder ++ orbitNegative

theorem bridges_ok : Certified bridges :=
  (((((((equality_ok.append positiveOrder_ok).append signedOrder_ok).append constantOrder_ok).append
    zeros_ok).append nonzeros_ok).append orbit_admissible.certified).append orbitOrder_ok).append
    orbitNegative_ok

theorem bridges_agree : Preserved bridges := by
  have a : Preserved equality := Preserved.both (fun x y => agree_seq guard (test x y))
    (fun _ _ => Iff.rfl)
  have b : Preserved positiveOrder := Preserved.both (fun x y => agree_seq guard (ord x y))
    (fun _ _ => Iff.rfl)
  have c : Preserved signedOrder := Preserved.both (fun x y => agree_bad guard (ord x y))
    (fun _ _ => Iff.rfl)
  have d : Preserved constantOrder := Preserved.both (fun x y => agree_seq guard (constant_order x y))
    (fun _ _ => Iff.rfl)
  have e : Preserved zeros := Preserved.both (fun _ _ => agree_seq (test _ _) (test _ _))
    (fun _ _ => Iff.rfl)
  have f : Preserved nonzeros := Preserved.both (fun _ _ => agree_bad (test _ _) (test _ _))
    (fun _ _ => Iff.rfl)
  have g : Preserved orbitEquality := Preserved.both (fun _ _ => agree_seq (test _ _) (test _ _))
    (fun _ _ => Iff.rfl)
  have h : Preserved orbitOrder := Preserved.both (fun _ _ => agree_seq (test _ _) (test _ _))
    (fun _ _ => Iff.rfl)
  have j : Preserved orbitNegative := Preserved.both (fun _ _ => agree_bad (test _ _) (test _ _))
    (fun _ _ => Iff.rfl)
  exact (((((((a.append b).append c).append d).append e).append f).append g).append h).append j

theorem boundary (b : Bool) {s : Bundle} (h : Preserved s) (v : Certified s) :
    Proves (core b ++ (bridges ++ s)) (target Twin.sentence) ∧
    ¬ Proves (smaller b ++ (bridges ++ s)) (target Twin.sentence) :=
  ⟨(extend b (bridges_ok.append v) Twin.sentence).1 Twin.proof,
    lost b ((bridges_agree.model bridges_ok).append (h.model v))⟩

end Square

end Hstar.Observation.Completion.Reflection.Work
