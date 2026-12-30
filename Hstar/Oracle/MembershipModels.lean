module

public import Hstar.Oracle.MembershipProof
public import Hstar.Oracle.MembershipMeaning

/-! # Separate universal validity from existence of a membership graph

The first conclusion needs no existence axiom. Exporting an arithmetic
consequence from the graph uses one further assumption for the whole
finite theory, together with the supplied proof of the export implication.
-/

@[expose] public section
namespace Hstar.Membership
open Power (Ctx Env push)
open Power.Base (sets)
local notation "P" => Power.Source.Proof
local notation "F" => Power.Source.Formula

variable {Γ : Ctx} {t : List Sentence} {p : Sentence}

def conjoin : List (F Γ) → F Γ
  | [] => .eq .zero .zero
  | a :: l => .and a (conjoin l)

def guard (t : List Sentence) : F [sets] := conjoin (t.map Formula.render)
def existsGraph (t : List Sentence) : F [] := .ex sets (guard t)
def consequence (t : List Sentence) (p : Sentence) : F [] :=
  .all sets (.imp (guard t) p.render)

universe u

def models {α : Type u} (e : α → α → Prop) (t : List Sentence) := ∀ a ∈ t, holds e a

theorem guard_iff (ρ : Env []) (a : Nat → Prop) :
    (guard t).trueAt (push (s := sets) ρ a) ↔ models (decode a) t := by
  induction t with
  | nil => exact ⟨fun _ _ k => (nomatch k),fun _ => rfl⟩
  | cons p t ih =>
    refine (and_congr (sentence p ρ a) ih).trans ?_
    simp only [models,List.mem_cons,forall_eq_or_imp]

theorem exists_iff (ρ : Env []) :
    (existsGraph t).trueAt ρ ↔ ∃ e : Nat → Nat → Prop, models e t := by
  refine ⟨?_,?_⟩
  · rintro ⟨a,h⟩
    exact ⟨_,(guard_iff ρ a).mp h⟩
  rintro ⟨e,h⟩
  refine ⟨encode e,(guard_iff ρ _).mpr ?_⟩
  rwa [decode_encode]

theorem consequence_iff (ρ : Env []) :
    (consequence t p).trueAt ρ ↔ ∀ e : Nat → Nat → Prop, models e t → holds e p := by
  constructor
  · intro h e i
    have u := (guard_iff (t := t) ρ (encode e))
    have v := sentence p ρ (encode e)
    rw [decode_encode] at u v
    exact v.mp (h _ (u.mpr i))
  intro h a i
  exact (sentence p ρ a).mpr (h _ ((guard_iff ρ a).mp i))

def weaken {q : F Γ} (d : P [] q) : (l : List (F Γ)) → P l q
  | [] => d
  | _ :: l => .weak (weaken d l)

def unpack {l : List (F Γ)} : {ps : List (F Γ)} → {q : F Γ} →
    P ps q → P l (conjoin ps) → P l q
  | [], _, d, _ => weaken d l
  | _ :: _, _, d, h => .impE (unpack (.impI d) (.andR h)) (.andL h)

def Proof.universal (d : Proof t p) : P [] (consequence t p) :=
  .allI (.impI (unpack d.render .hyp))

/-- The consumer may depend on the very graph used by the proof.
The resulting arithmetic sentence has no free graph parameter. -/
def Proof.exportTo (d : Proof t p) {q : F []}
    (k : P [guard t, p.render] (q.shift sets)) : P [existsGraph t] q := by
  have u : P [] (.imp p.render (.imp (guard t) (q.shift sets))) := .impI (.impI k)
  exact .exE .hyp (.impE (.impE (weaken u _) (unpack d.render .hyp)) .hyp)

end Hstar.Membership
