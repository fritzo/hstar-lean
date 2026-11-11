module

public import Hstar.PolynomialTypes
public import Hstar.PolynomialData
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
import Hstar.AApplications
import Hstar.CallbackObservations
import Hstar.BohmStrictness

/-! Observation density and the exact nullary range of a uniform polynomial cast. -/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior Context)
open Observation.Behavior

theorem raw_traceCover {m : Nat} (arity : Fin m → Nat) (x : Behavior) :
    (cast arity).TraceCover x :=
  fun args => aConstructor_head_trace_iff (Algebra.denote (generator arity)) [x] args

/-- Every successful context on a proper fixed point is witnessed by one
finite constructor join below that point. -/
theorem raw_fixed_context_density {m : Nat} {arity : Fin m → Nat} {x : Behavior}
    (hx : app (raw arity) x = x) (ht : x ≠ ⊤) (c : Context) (hc : c.act x ≠ ⊥) :
    ∃ v, ConstructorJoin arity v ∧ v ≤ x ∧ c.act v ≠ ⊥ := by
  have hvalid : Valid arity x := by
    by_contra h
    exact ht (hx.symm.trans ((cast arity).rejects_invalid x h))
  rw [← hx] at hc
  obtain ⟨v, hv, hl, ho⟩ :=
    constructor_join_context_density (cast arity) (raw_traceCover arity x) hvalid c hc
  exact ⟨v, hv, hl.trans_eq hx, ho⟩

/-- The finite constructor operator takes its payloads and then its handlers. -/
def constructorOperator {m : Nat} (i : Fin m) (k : Nat) : Term :=
  ((List.ofFn (fun j : Fin k => Expr.var (ReadbackScope.old m j))).reverse.foldl Expr.app
    (.var (ReadbackScope.bound k m i))).abstractAll

def constructorValue {m : Nat} (i : Fin m) (xs : List Behavior) : Behavior :=
  applyList (Algebra.denote (constructorOperator i xs.length)) xs

theorem constructorOperator_apply {m k : Nat} (i : Fin m) (xs : List Behavior)
    (hlen : xs.length = k) (env : Fin m → Behavior) :
    applyList (applyList (Algebra.denote (constructorOperator i k)) xs)
      (List.ofFn env).reverse = applyList (env i) xs := by
  subst k
  obtain ⟨fields, hfields⟩ := ReadbackScope.exists_reverse_ofFn xs rfl
  have he := Expr.abstractAll_apply
    ((List.ofFn (fun j : Fin xs.length => Expr.var (ReadbackScope.old m j))).reverse.foldl
      Expr.app (.var (ReadbackScope.bound xs.length m i))) (ReadbackScope.extend fields env)
  rw [reverse_ofFn_extend, hfields, applyList_append, Expr.eval_foldl_app] at he
  simp only [Algebra.eval, ReadbackScope.extend_bound, List.map_reverse, List.map_ofFn,
    Function.comp_def, ReadbackScope.extend_old] at he
  rwa [hfields] at he

theorem constructorValue_apply {m : Nat} (i : Fin m) (xs : List Behavior) (env : Fin m → Behavior) :
    applyList (constructorValue i xs) (List.ofFn env).reverse = applyList (env i) xs :=
  constructorOperator_apply i xs rfl env

theorem constructorValue_fixed {m : Nat} {arity : Fin m → Nat} (i : Fin m)
    (xs : List Behavior) (hlen : xs.length = arity i) :
    app (raw arity) (constructorValue i xs) = constructorValue i xs := by
  apply (cast arity).fixed_of_natural
  intro s env
  rw [constructorValue_apply, constructorValue_apply]
  exact (post_apply _ s _ _ hlen).le

def nullaryJoin {m : Nat} (tags : Finset (Fin m)) : Behavior :=
  tags.sup (fun i => constructorValue i [])

theorem nullaryJoin_apply {m : Nat} (tags : Finset (Fin m)) (env : Fin m → Behavior) :
    applyList (nullaryJoin tags) (List.ofFn env).reverse = tags.sup env := by
  classical
  induction tags using Finset.induction_on with
  | empty => simp [nullaryJoin, applyList_bot]
  | insert i tags hi ih =>
    rw [nullaryJoin, Finset.sup_insert, applyList_sup, constructorValue_apply]
    rw [← nullaryJoin, ih, Finset.sup_insert]
    rfl

theorem nullaryJoin_injective (m : Nat) : Function.Injective (nullaryJoin (m := m)) := by
  classical
  intro a b h
  ext i
  have heval (s : Finset (Fin m)) :
      applyList (nullaryJoin s) (List.ofFn (fun j => if j = i then ⊤ else (⊥ : Behavior))).reverse =
        if i ∈ s then ⊤ else ⊥ := by
    rw [nullaryJoin_apply]
    split
    · rename_i hi
      exact _root_.le_top.antisymm (by simpa using Finset.le_sup (f := fun j =>
        if j = i then (⊤ : Behavior) else ⊥) hi)
    · rename_i hi
      apply le_antisymm _ _root_.bot_le
      apply Finset.sup_le
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [hji]
  have hh := (heval a).symm.trans ((congrArg (fun x =>
    applyList x (List.ofFn (fun j => if j = i then ⊤ else (⊥ : Behavior))).reverse) h).trans (heval b))
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [ha, hb, _root_.top_ne_bot] at hh ⊢

theorem nullaryJoin_ne_top {m : Nat} (tags : Finset (Fin m)) : nullaryJoin tags ≠ ⊤ := by
  intro h
  have he := nullaryJoin_apply tags (fun _ => ⊥)
  rw [h, applyList_top] at he
  exact _root_.top_ne_bot (he.trans (le_antisymm (Finset.sup_le fun _ _ => le_rfl) _root_.bot_le))

private theorem constructorJoin_nullary {m : Nat} {v : Behavior}
    (hv : ConstructorJoin (fun _ : Fin m => 0) v) : ∃ tags : Finset (Fin m), v = nullaryJoin tags := by
  induction hv with
  | bot => exact ⟨∅, rfl⟩
  | head i xs hlen heval =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hlen
    subst xs
    refine ⟨{i}, eq_of_applyList_fin m _ _ fun env => ?_⟩
    rw [heval, nullaryJoin_apply, Finset.sup_singleton]
    rfl
  | sup _ _ ihv ihw =>
    classical
    obtain ⟨a, rfl⟩ := ihv
    obtain ⟨b, rfl⟩ := ihw
    exact ⟨a ∪ b, (Finset.sup_union).symm⟩

theorem raw_nullary_fixed_iff {m : Nat} (x : Behavior) :
    app (raw (fun _ : Fin m => 0)) x = x ↔ x = ⊤ ∨ ∃ tags : Finset (Fin m), x = nullaryJoin tags := by
  classical
  constructor
  · intro hx
    by_cases ht : x = ⊤
    · exact Or.inl ht
    let tags := Finset.univ.filter (fun i : Fin m => constructorValue i [] ≤ x)
    refine Or.inr ⟨tags, le_antisymm ?_ (Finset.sup_le fun i hi => (Finset.mem_filter.mp hi).2)⟩
    apply le_of_context_ne_bot
    intro c hc
    obtain ⟨v, hv, hl, ho⟩ := raw_fixed_context_density hx ht c hc
    obtain ⟨s, rfl⟩ := constructorJoin_nullary hv
    have hsub : s ⊆ tags := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.le_sup hi).trans hl⟩
    intro hz
    exact ho (((c.act_mono (Finset.sup_mono hsub)).trans_eq hz).antisymm _root_.bot_le)
  · rintro (rfl | ⟨tags, rfl⟩)
    · exact _root_.le_top.antisymm (raw_extensive _ _)
    induction tags using Finset.induction_on with
    | empty =>
      apply (cast _).fixed_of_natural
      exact Natural.bot _
    | insert i tags hi ih =>
      rw [nullaryJoin, Finset.sup_insert, ← nullaryJoin, raw_preservesJoin _ _ _,
        constructorValue_fixed (arity := fun _ => 0) i [] rfl, ih]

/-- The nullary inhabitants are indexed without repetition by an optional
set of tags, where none denotes top and the empty set denotes bottom. -/
noncomputable def nullaryInhabitantsEquiv (m : Nat) :
    Option (Finset (Fin m)) ≃ {x // app (raw (fun _ : Fin m => 0)) x = x} :=
  Equiv.ofBijective (fun tags => ⟨tags.elim ⊤ nullaryJoin,
    (raw_nullary_fixed_iff _).mpr (by cases tags with
      | none => exact Or.inl rfl
      | some s => exact Or.inr ⟨s, rfl⟩)⟩)
    ⟨by
      intro a b h
      have hv := congrArg Subtype.val h
      cases a <;> cases b
      · rfl
      · exact False.elim (nullaryJoin_ne_top _ hv.symm)
      · exact False.elim (nullaryJoin_ne_top _ hv)
      · exact congrArg some (nullaryJoin_injective m hv),
    fun ⟨x, hx⟩ => by
      rcases (raw_nullary_fixed_iff x).mp hx with h | ⟨tags, h⟩
      · exact ⟨none, Subtype.ext h.symm⟩
      · exact ⟨some tags, Subtype.ext h.symm⟩⟩

@[instance_reducible] noncomputable def nullaryInhabitantsFintype (m : Nat) :
    Fintype {x // app (raw (fun _ : Fin m => 0)) x = x} :=
  Fintype.ofEquiv _ (nullaryInhabitantsEquiv m)

theorem nullaryInhabitants_card (m : Nat) :
    @Fintype.card _ (nullaryInhabitantsFintype m) = 2 ^ m + 1 := by
  let := nullaryInhabitantsFintype m
  rw [← Fintype.card_congr (nullaryInhabitantsEquiv m), Fintype.card_option,
    Fintype.card_finset, Fintype.card_fin]

end Hstar.Polynomial
