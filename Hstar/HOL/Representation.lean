module

public import Hstar.Projection.Handoff
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedTypes
import Hstar.Oracle.FiniteRange
import Hstar.Projection.Polynomial

/-! # Total values for higher-order logic

The arithmetic and list decoders use one callable set model without nested
universes. The local Boolean observer tests just the two total selectors.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.HOL
open Projection Projection.Representation Reflection Work
open Hstar.Pomagma.CompletedWorkZ2Ext
open Hstar.Pomagma.CompletedWorkZ2 (ZTRUE)
open DataTerms (value value_app)
open ScottData (vk vi)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "F" => (K ▹ I)

abbrev base := FirstOrder.Applying.premise

theorem forgetLinks {A : Type} (o : FirstOrder.Ops A) (i : linked.true o) : base.true o := by
  obtain ⟨_,z,m,_⟩ := (linked_iff o).mp i
  exact (FirstOrder.Applying.premise_iff o).mpr ⟨z,m⟩

theorem base_true : base.true FirstOrder.concrete := forgetLinks _ linked_true

abbrev bundle := Arithmetic.theory base
def draft := draftFor base

theorem inventory : draft.map Schema.Clause.family = bundle ∧
    draft.length = 33 ∧ draft.all Schema.Clause.allowed = true :=
  ⟨exact_for base,allowed_for base⟩

theorem certified : Certified bundle := Arithmetic.certified base_true

theorem no_false : ¬ Proves bundle (truth Work.absurd) := false_underivable certified

theorem sound (σ : ℕ → Completion) : draft.Forall (Handoff.accepts σ) := by
  simpa only [draft,List.forall_iff_forall_mem,Handoff.equivalent] using holds_for base_true σ

/-- Every signed deduction also works with the eight-level premise. -/
theorem extendTo {p : Claim} {u : FirstOrder.Form 0}
    (h : Proves (Arithmetic.theory u) (FirstOrder.claim base))
    (d : Proves bundle p) : Proves (Arithmetic.theory u) p := by
  apply Signed.replay _ d
  refine ((Signed.Handles.append (Signed.native (Arithmetic.core_in u)) ?_).append
    (Signed.native (fun _ i => List.mem_append_left _ (List.mem_append_right _ i)))).append
      (Signed.native (fun _ i => List.mem_append_right _ i))
  intro c m σ l a e _
  obtain rfl := List.mem_singleton.mp m
  cases e with
  | forward => exact (FirstOrder.Key.derive_iff (Arithmetic.core_in u) base).mpr h
  | reverse _ _ i => cases i

theorem withLinks {p : Claim} (d : Proves bundle p) : Proves (Arithmetic.theory linked) p :=
  extendTo (FirstOrder.derive (Arithmetic.core_in linked) (Arithmetic.fact linked) forgetLinks) d

theorem inheritProof {p : Claim} (d : Proves bundle p) : Proves Representation.bundle p :=
  extendTo (FirstOrder.derive (Arithmetic.core_in levels) derive_linked forgetLinks) d

theorem irrational_replay : Arithmetic.Projects linked irrational :=
  rootTwo.project (rootTwo.eliminate (descent_from (Arithmetic.fact linked)))

theorem sum_replay : Arithmetic.Projects linked sums :=
  commutes.project (commutes.eliminate (sum_from (Arithmetic.fact linked)))

/-- Equality in the output presentation is tested only at total inputs. -/
def Agree (total : Completion → Prop) (b f g : Completion) :=
  ∀ x, total x → b •ₐ (f •ₐ x) = b •ₐ (g •ₐ x)

def arrow (a b f : Completion) := value .typeArrow •ₐ a •ₐ b •ₐ f

/-- Agreement on the other fixed points is the exact extra obligation. -/
theorem arrow_iff {a : Completion} (ha : value .closure •ₐ a = a)
    {total : Completion → Prop} (fixed : ∀ x, total x → a •ₐ x = x) (b f g : Completion) :
    arrow a b f = arrow a b g ↔ Agree total b f g ∧
      Agree (fun x => a •ₐ x = x ∧ ¬total x) b f g := by
  rw [arrow,arrow,arrow_eq_iff ha]
  refine ⟨fun h => ⟨fun x i => h x (fixed x i),fun x i => h x i.1⟩,?_⟩
  rintro ⟨h,k⟩ x i
  by_cases j : total x
  · exact h x j
  exact k x ⟨i,j⟩

/-- Equational validity and entailment from truth use the existing tags. -/
theorem sequent (x y : Completion) :
    Z2SEQ ZTRUE (Shallow.Basis.concrete.atom x y) ↔ x = y :=
  (show _ ↔ Z2VALID _ from ⟨z2_seq_true_to_valid,z2_valid_to_seq_true⟩).trans
    ((compatible (.atom x y)).symm.trans (equal_iff x y))

theorem arrow_export {a : Completion} (ha : value .closure •ₐ a = a)
    {total : Completion → Prop} (fixed : ∀ x, total x → a •ₐ x = x) (b f g : Completion)
    (extra : Agree (fun x => a •ₐ x = x ∧ ¬total x) b f g) :
    Z2SEQ ZTRUE (Shallow.Basis.concrete.atom (arrow a b f) (arrow a b g)) ↔ Agree total b f g :=
  (sequent ..).trans ((arrow_iff ha fixed ..).trans (and_iff_left extra))

def TotalBool (x : Completion) := x = value K ∨ x = value F

def boolCast := embed Behavior.boolCast

theorem bool_fixed (x : Completion) :
    boolCast •ₐ x = x ↔ x = embed ⊥ ∨ TotalBool x ∨ x = embed Top.top := by
  rw [boolCast,bool_fixed_iff,TotalBool,value_app]
  change _ ↔ x = embed ⊥ ∨ (x = embed (Algebra.denote .k) ∨
    x = app (embed (Algebra.denote .k)) (embed (Algebra.denote .identity))) ∨ _
  rw [app_embed]
  simp only [Behavior.falseSelector,or_assoc]
  constructor
  · rintro ⟨_,rfl,rfl | rfl | rfl | rfl⟩ <;> simp
  rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_,rfl,by simp⟩

def table := Formal.push Formal.first Formal.second

theorem table_at (f : Completion) :
    value table •ₐ f = pair (f •ₐ value K) (f •ₐ value F) := by
  simp only [table,Formal.push,Formal.pointwise,Formal.first,Formal.second,DataTerms.value_comp,value_app]
  change Cut.OpenModel.push Cut.OpenModel.hd Cut.OpenModel.tl •ₐ f = _
  rw [Cut.OpenModel.push_at,Cut.OpenModel.hd,Cut.OpenModel.tl,tran_apply,identity_apply,
    tran_apply,identity_apply]
  rfl

theorem table_iff (f g : Completion) :
    value table •ₐ f = value table •ₐ g ↔ ∀ x, TotalBool x → f •ₐ x = g •ₐ x := by
  rw [table_at,table_at,Cut.OpenModel.pair_eq]
  exact ⟨fun ⟨i,j⟩ _ h => h.elim (fun e => e.symm ▸ i) (fun e => e.symm ▸ j),
    fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩⟩

theorem boolean_export (f g : Completion) :
    Z2SEQ ZTRUE (Shallow.Basis.concrete.atom (value table •ₐ f) (value table •ₐ g)) ↔
      ∀ x, TotalBool x → f •ₐ x = g •ₐ x :=
  (sequent ..).trans (table_iff ..)

theorem bool_arrow (b f g : Completion) :
    Z2SEQ ZTRUE (Shallow.Basis.concrete.atom
      (value table •ₐ comp b f) (value table •ₐ comp b g)) ↔ Agree TotalBool b f g := by
  simp only [boolean_export,comp_apply,Agree]

def constant := K ▹ K
def branch := pack K K

theorem k_ne_bot : value K ≠ embed ⊥ := by
  intro h
  have e := congrArg (fun f => f •ₐ value F •ₐ value K) h
  rw [vk,bot_apply,bot_apply] at e
  exact projections_ne (h.trans e.symm)

/-- A constant and a strict test agree at both total values and differ at bottom. -/
theorem unsafe_cast :
    value table •ₐ value constant = value table •ₐ value branch ∧
    arrow boolCast boolCast (value constant) ≠ arrow boolCast boolCast (value branch) := by
  have eq (x : Completion) : value branch •ₐ x = x •ₐ value K •ₐ value K := by
    rw [branch,pack,value_app,value_app]
    exact Horn.pair_at ..
  have t := (bool_fixed (value K)).mpr (.inr (.inl (.inl rfl)))
  have b := (bool_fixed (embed ⊥)).mpr (.inl rfl)
  constructor
  · rw [table_iff]
    rintro _ (rfl|rfl) <;> simp only [constant,value_app,vk,eq,vi]
  intro h
  have i := congrArg (app · (embed ⊥)) h
  change arrow _ _ _ •ₐ _ = arrow _ _ _ •ₐ _ at i
  have atArg (f : Completion) :
      arrow boolCast boolCast f •ₐ embed ⊥ = boolCast •ₐ (f •ₐ (boolCast •ₐ embed ⊥)) :=
    Pomagma.Completed.arrow_apply ..
  rw [atArg,atArg,b,eq,bot_apply,bot_apply,b,constant,value_app,vk,t] at i
  exact k_ne_bot i

end Hstar.Observation.Completion.HOL
