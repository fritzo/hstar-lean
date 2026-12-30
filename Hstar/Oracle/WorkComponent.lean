module

public import Hstar.Oracle.WorkSquare
public import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.WorkBridge

/-! # Positive predicates commute with the square interpretation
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

/-- The product interpretation of the proposition is conjunction of its two readings. -/
structure Component (p : Term) : Prop where
  single : Form v(p)
  square : Twin.Form v(p)
  iff : ∀ e : Two, Twin.Holds v(p) e ↔ ∀ i, Flat.Holds v(p) (e i)

theorem test (f g : Term) : Component (atom f g) := by
  constructor
  · rw [atom_value]; exact Form.atom _ _
  · rw [atom_value]; exact Twin.Form.atom _ _
  intro e
  rw [atom_value,Twin.holds_atom]
  simp only [holds_atom]
  exact ⟨fun h i => congrFun h i,fun h => funext h⟩

variable {p q : Term}

theorem Component.push (i : Component p) (j : Component q) : Component (Formal.push p q) := by
  constructor
  · rw [Finite.value_push]; exact i.single.push j.single
  · rw [Finite.value_push]; exact i.square.push j.square
  intro e
  simp only [Finite.value_push,Twin.holds_push,holds_push,i.iff,j.iff,forall_and]

theorem Component.pull (i : Component p) (f : Term) : Component (p ◆ f) := by
  constructor
  · rw [dot_value]; exact i.single.pull _
  · rw [dot_value]; exact i.square.pull _
  intro e
  simp only [dot_value,Twin.holds_dot,holds_dot,i.iff]
  rfl

theorem Component.universal (i : Component p) : Component (every p) := by
  constructor
  · rw [every,deny_value,neg_value]
    exact i.single.neg.all
  · rw [every,deny_value,neg_value]
    exact i.square.neg.all
  intro e
  simp only [every,deny_value,neg_value,Twin.holds_all i.square.neg.all,
    holds_all i.single.neg.all,Twin.holds_neg i.square,holds_neg i.single,i.iff,not_not]
  exact ⟨fun h k x => h (fun _ => x) k,fun h x k => h k (x k)⟩

theorem Component.constantNeg (i : Component p) (e : ∀ x y, Flat.Holds v(p) x ↔ Flat.Holds v(p) y) :
    Component (neg p) := by
  constructor
  · rw [neg_value]; exact i.single.neg
  · rw [neg_value]; exact i.square.neg
  intro a
  simp only [neg_value,Twin.holds_neg i.square,holds_neg i.single,i.iff]
  exact ⟨fun h k m => h fun j => (e _ _).mp m,fun h m => h false (m false)⟩

def Agree (c : Claim) := accepts c ↔ c.True

theorem agree_seq (i : Component p) (j : Component q) : Agree (seq p q) := by
  rw [Agree,seq_iff]
  change Twin.meaning v(push p q) ↔ _
  rw [Finite.value_push,Twin.push_iff]
  constructor
  · intro a
    exact ⟨i.single,j.single,fun e h => (j.iff (fun _ => e)).mp
      (a.apply ((i.iff _).mpr fun _ => h)) false⟩
  intro a
  exact ⟨i.square,j.square,fun e h => (j.iff e).mpr fun k => a.apply ((i.iff e).mp h k)⟩

theorem agree_bad (i : Component p) (j : Component q) : Agree (bad p q) :=
  not_congr (agree_seq i j)

theorem agree_valid (i : Component p) : Agree (truth p) := by
  constructor
  · intro h
    exact ⟨i.single,fun e => (i.iff (fun _ => e)).mp (h.2 _) false⟩
  intro h
  exact ⟨i.square,fun e => (i.iff e).mpr fun _ => h.2 _⟩

theorem agree_invalid (i : Component p) : Agree (falsehood p) := not_congr (agree_valid i)

theorem agree_form (i : Component p) : Agree (formed p) :=
  ⟨fun _ => i.single,fun _ => i.square⟩

theorem guard : Component T := test _ _
theorem ord (f g : Term) : Component (order f g) := test _ _
theorem constant_order (f g : Term) : Component (neg (order (K ▹ f) (K ▹ g))) :=
  (ord _ _).constantNeg (fun x y => by simp only [order_at,constant_at])

end Square

end Hstar.Observation.Completion.Reflection.Work
