module

public import Hstar.Oracle.WorkExtension
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.CompletedOrder

/-! # Concrete abbreviations and their readings for signed facts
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

def seq (p q : Term) := Claim.yes .proof (push p q)
def bad (p q : Term) := Claim.no .proof (push p q)
def truth (q : Term) := Claim.yes .valid q
def falsehood (q : Term) := Claim.no .valid q
def formed (p : Term) := Claim.yes .form p
def strict (f : Term) := Claim.yes .strict f
def closed (f : Term) := Claim.yes .closure f
def order (x y : Term) := atom (x.join y) y
def zero (f : Term) := atom f BOT
def absurd := atom (K ▹ BOT) (K ▹ TOP)
def every (p : Term) := deny (neg p)

theorem seq_iff (p q : Term) : (seq p q).True ↔ Seq v(p) v(q) := by
  change meaning v(push p q) ↔ _
  rw [Finite.value_push,Exchange.push_iff]

theorem bad_iff (p q : Term) : (bad p q).True ↔ ¬ Seq v(p) v(q) :=
  not_congr (seq_iff p q)

theorem atom_value (p q : Term) : v(atom p q) = concrete.atom v(p) v(q) := by
  rw [Spell.atom,value_comp,Finite.value_push]
  rfl

theorem deny_value (p : Term) : v(deny p) = concrete.all v(p) :=
  evaluate_all Exchange.validOrbit (Delta.code p)

theorem neg_value (p : Term) : v(neg p) = concrete.all (concrete.dot v(p) concrete.tl) :=
  evaluate_negative Exchange.validOrbit (Delta.code p)

theorem first_value : v(first) = concrete.hd := eval_hd Exchange.validOrbit
theorem second_value : v(second) = concrete.tl := eval_tl Exchange.validOrbit

theorem dot_value (p q : Term) : v(p ◆ q) = concrete.dot v(p) v(q) := value_comp p q

theorem join_value (p q : Term) : v(p.join q) = v(p) ⊔ v(q) := by
  change v(Term.j ▹ p ▹ q) = _
  rw [value_app,value_app]
  exact j_apply ..

theorem bot_at (e : Completion) : app v(BOT) e = v(BOT) := by
  rw [DataTerms.value_bot,bot_apply]

theorem true_top : (truth T).True := by
  change Form v(T) ∧ ∀ e, Flat.Holds v(T) e
  rw [Spell.top,atom_value]
  exact ⟨Form.atom _ _,fun e => (holds_atom _ _ e).mpr rfl⟩

theorem valid_iff (p : Term) : (truth p).True ↔ Seq v(T) v(p) :=
  ⟨fun h => ⟨true_top.1,h.1,fun e _ => h.2 e⟩,
    fun i => ⟨i.2.1,fun e => i.apply (true_top.2 e)⟩⟩

theorem proof_iff (p : Term) : (seq T p).True ↔ (truth p).True :=
  (seq_iff ..).trans (valid_iff p).symm

theorem certified_cons {f : Family} {s : Bundle} (i : ∀ σ, (f σ).Sound)
    (j : Certified s) : Certified (f :: s) := by
  intro c m
  rcases List.mem_cons.mp m with rfl | m
  · exact i
  exact j c m

theorem nil : Certified [] := by intro c i; cases i

theorem iff_pair (p q : Claim) (h : p.True ↔ q.True) :
    (Rule.mk [p] q).Sound ∧ (Rule.mk [q] p).Sound :=
  ⟨fun i => h.mp i,fun i => h.mpr i⟩

def both (p q : Term → Term → Claim) : Bundle :=
  [two fun x y => ⟨[p x y],q x y⟩,two fun x y => ⟨[q x y],p x y⟩]

theorem certify_both {p q : Term → Term → Claim} (h : ∀ x y, (p x y).True ↔ (q x y).True) :
    Certified (both p q) :=
  certified_cons (fun σ => (iff_pair _ _ (h (σ 0) (σ 1))).1)
    (certified_cons (fun σ => (iff_pair _ _ (h (σ 0) (σ 1))).2) nil)

end Hstar.Observation.Completion.Reflection.Work
