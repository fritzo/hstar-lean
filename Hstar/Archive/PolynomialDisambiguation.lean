module

import Hstar.TypeClosure

public import Hstar.Polynomial.Inhabitants
public import Hstar.TypeIntersection
import Hstar.CallbackObservations

/-!
# A uniform finite disambiguator for Church polynomial signatures

A field projection extracts one payload from all constructors of its tag.
For a multi-tag signature, dispatch reconstructs the selected constructor
from these projections and probes for a different tag. A singleton signature
reconstructs directly, including on bottom. The empty signature returns top.
-/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior Context)
open Observation.Behavior

def dispatchExpr {m : Nat} (f : Expr (Fin 1)) (env : Fin m → Expr (Fin 1)) :
    Expr (Fin 1) :=
  (List.ofFn env).reverse.foldl Expr.app f

private def dispatch {m : Nat} (p : Behavior) (env : Fin m → Behavior) : Behavior :=
  applyList p (List.ofFn env).reverse

private theorem eval_dispatchExpr {m : Nat} (f : Expr (Fin 1))
    (env : Fin m → Expr (Fin 1)) (e : Fin 1 → Behavior) :
    Algebra.eval e (dispatchExpr f env) =
      dispatch (Algebra.eval e f) (fun i => Algebra.eval e (env i)) := by
  rw [dispatchExpr, Expr.eval_foldl_app, List.map_reverse, List.map_ofFn]
  rfl

private theorem dispatch_mono {m : Nat} {p q : Behavior} (h : p ≤ q)
    (env : Fin m → Behavior) : dispatch p env ≤ dispatch q env :=
  applyList_mono h _

def projectExpr {m : Nat} (arity : Fin m → Nat) (i : Fin m) (k : Fin (arity i)) :
    Expr (Fin 1) :=
  dispatchExpr (.var 0) fun j => if h : j = i then
    .const ((Expr.var (h.symm ▸ k) : Expr (Fin (arity j))).abstractAll) else .const .bottom

private def project {m : Nat} (arity : Fin m → Nat) (i : Fin m) (k : Fin (arity i))
    (p : Behavior) : Behavior :=
  dispatch p fun j => if h : j = i then
    Algebra.denote ((Expr.var (h.symm ▸ k) : Expr (Fin (arity j))).abstractAll) else ⊥

private theorem eval_projectExpr {m : Nat} (arity : Fin m → Nat) (i : Fin m)
    (k : Fin (arity i)) (e : Fin 1 → Behavior) :
    Algebra.eval e (projectExpr arity i k) = project arity i k (e 0) := by
  rw [projectExpr, eval_dispatchExpr, project]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h, Algebra.eval, denote_bottom]

def rebuildExpr {m : Nat} (arity : Fin m → Nat) (i : Fin m) : Expr (Fin 1) :=
  dispatchExpr (.const (constructorOperator i (arity i))) (projectExpr arity i)

private def rebuild {m : Nat} (arity : Fin m → Nat) (i : Fin m) (p : Behavior) : Behavior :=
  constructorValue i (List.ofFn (fun k => project arity i k p)).reverse

private theorem eval_rebuildExpr {m : Nat} (arity : Fin m → Nat) (i : Fin m)
    (e : Fin 1 → Behavior) :
    Algebra.eval e (rebuildExpr arity i) = rebuild arity i (e 0) := by
  rw [rebuildExpr, eval_dispatchExpr, rebuild, constructorValue]
  simp only [Algebra.eval, eval_projectExpr, List.length_reverse, List.length_ofFn, dispatch]

def otherTagExpr {m : Nat} (i : Fin m) : Expr (Fin 1) :=
  dispatchExpr (.var 0) fun j => .const (if j = i then .bottom else .top)

private def otherTag {m : Nat} (i : Fin m) (p : Behavior) : Behavior :=
  dispatch p (fun j => if j = i then ⊥ else ⊤)

private theorem eval_otherTagExpr {m : Nat} (i : Fin m)
    (e : Fin 1 → Behavior) :
    Algebra.eval e (otherTagExpr i) = otherTag i (e 0) := by
  rw [otherTagExpr, eval_dispatchExpr, otherTag]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h, Algebra.eval, denote_bottom, denote_top]

def disambiguatorBody {m : Nat} (arity : Fin m → Nat) : Expr (Fin 1) :=
  if m = 0 then .const .top else if hm : m = 1 then
    rebuildExpr arity ⟨0, by omega⟩
  else
    dispatchExpr (.var 0) fun i => .app (.const (constantTerm (arity i)))
      (.app (.app (.const .j) (rebuildExpr arity i)) (otherTagExpr i))

/-- Finite SKJ syntax, computed from the arities alone. -/
def disambiguatorTerm {m : Nat} (arity : Fin m → Nat) : Term :=
  Expr.closeFin (disambiguatorBody arity).bindFin

def disambiguator {m : Nat} (arity : Fin m → Nat) : Behavior :=
  Algebra.denote (disambiguatorTerm arity)

def exactTerm {m : Nat} (arity : Fin m → Nat) : Term :=
  .app (.app .intersection (rawTerm arity)) (disambiguatorTerm arity)

theorem denote_exactTerm {m : Nat} (arity : Fin m → Nat) :
    (Algebra.denote (exactTerm arity) : Behavior) = intersection (raw arity) (disambiguator arity) :=
  intersection_apply _ _

private theorem disambiguator_apply {m : Nat} (arity : Fin m → Nat) (p : Behavior) :
    app (disambiguator arity) p =
      if m = 0 then ⊤ else if hm : m = 1 then rebuild arity ⟨0, by omega⟩ p else
        dispatch p (fun i => constant (arity i) (rebuild arity i p ⊔ otherTag i p)) := by
  simp only [disambiguator, disambiguatorTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply]
  by_cases hz : m = 0
  · simp [disambiguatorBody, hz, Algebra.eval, denote_top]
  by_cases ho : m = 1
  · simp [disambiguatorBody, ho, eval_rebuildExpr]
  · simp only [Nat.reduceAdd, disambiguatorBody, hz, ↓reduceIte, ho, ↓reduceDIte, Fin.isValue,
        eval_dispatchExpr, Algebra.eval, Fin.cases_zero, eval_rebuildExpr, eval_otherTagExpr, Algebra.j_apply]
    congr 1
    funext i
    exact constantTerm_apply _ _

theorem disambiguator_semi :
    disambiguator (fun _ : Fin 1 => 0) =
      app (Algebra.denote .k) (Algebra.denote .identity) := by
  apply ext
  intro p
  rw [disambiguator_apply]
  simp only [Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte, k_apply, rebuild]
  apply ext
  intro x
  have h := constructorValue_apply (⟨0, by omega⟩ : Fin 1)
    (List.ofFn (fun k : Fin 0 => project (fun _ : Fin 1 => 0) ⟨0, by omega⟩ k p)).reverse (fun _ => x)
  simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, applyList, Behavior.identity_apply] using h

private theorem project_constructor {m : Nat} {arity : Fin m → Nat} (i : Fin m)
    (xs : Fin (arity i) → Behavior) (k : Fin (arity i)) :
    project arity i k (constructorValue i (List.ofFn xs).reverse) = xs k := by
  rw [project, dispatch, constructorValue_apply]
  simp [Expr.abstractAll_apply, Algebra.eval]

private theorem rebuild_constructor {m : Nat} {arity : Fin m → Nat} (i : Fin m)
    (xs : Fin (arity i) → Behavior) :
    rebuild arity i (constructorValue i (List.ofFn xs).reverse) =
      constructorValue i (List.ofFn xs).reverse := by
  simp only [rebuild, project_constructor]

private theorem constructor_le_rebuild {m : Nat} {arity : Fin m → Nat} (i : Fin m)
    (xs : Fin (arity i) → Behavior) {p : Behavior}
    (h : constructorValue i (List.ofFn xs).reverse ≤ p) :
    constructorValue i (List.ofFn xs).reverse ≤ rebuild arity i p := by
  apply le_of_applyList_fin m
  intro env
  rw [rebuild, constructorValue_apply, constructorValue_apply]
  apply applyList_mono₂ le_rfl
  apply (ReadbackScope.forall₂_reverse_ofFn _ _ _).mpr
  intro k
  rw [← project_constructor i xs k]
  exact dispatch_mono h _

private theorem otherTag_constructor {m : Nat} {arity : Fin m → Nat} (i j : Fin m)
    (xs : Fin (arity j) → Behavior) :
    otherTag i (constructorValue j (List.ofFn xs).reverse) = if j = i then ⊥ else ⊤ := by
  rw [otherTag, dispatch, constructorValue_apply]
  by_cases h : j = i <;> simp [h, applyList_bot, applyList_top]

private theorem dispatch_rebuild_constructor {m : Nat} {arity : Fin m → Nat}
    (i : Fin m) (xs : Fin (arity i) → Behavior) (p : Behavior) :
    dispatch (constructorValue i (List.ofFn xs).reverse)
      (fun j => constant (arity j) (rebuild arity j p ⊔ otherTag j p)) =
        rebuild arity i p ⊔ otherTag i p := by
  rw [dispatch, constructorValue_apply]
  simpa only [List.append_nil, applyList] using
    apply_constant_prefix (arity i) (rebuild arity i p ⊔ otherTag i p)
      (List.ofFn xs).reverse [] (by simp)

private theorem disambiguator_constructor {m : Nat} {arity : Fin m → Nat} (i : Fin m)
    (xs : Fin (arity i) → Behavior) :
    app (disambiguator arity) (constructorValue i (List.ofFn xs).reverse) =
      constructorValue i (List.ofFn xs).reverse := by
  have hm : m ≠ 0 := Fin.pos i |>.ne'
  rw [disambiguator_apply]
  simp only [ite_eq_right hm]
  split
  · rename_i h
    have hi : (⟨0, by omega⟩ : Fin m) = i := by
      apply Fin.ext
      have := i.isLt
      simp only
      omega
    rw [hi, rebuild_constructor]
  · rw [dispatch_rebuild_constructor, rebuild_constructor, otherTag_constructor]
    simp

private theorem constructorJoin_induct {m : Nat} {arity : Fin m → Nat} {v : Behavior}
    (hv : ConstructorJoin arity v) {P : Behavior → Prop} (hb : P ⊥)
    (hc : ∀ i (xs : Fin (arity i) → Behavior), P (constructorValue i (List.ofFn xs).reverse))
    (hj : ∀ {v w}, P v → P w → P (v ⊔ w)) : P v := by
  induction hv with
  | bot => exact hb
  | head i xs hlen heval =>
    obtain ⟨fields, rfl⟩ := ReadbackScope.exists_reverse_ofFn xs hlen
    have he := eq_of_applyList_fin m _ (constructorValue i (List.ofFn fields).reverse) fun env =>
      (heval env).trans (constructorValue_apply i _ env).symm
    rw [he]
    exact hc i fields
  | sup _ _ hv hw => exact hj hv hw

private theorem exists_constructor_le_of_nonbot {m : Nat} {arity : Fin m → Nat} {p : Behavior}
    (hraw : app (raw arity) p = p) (ht : p ≠ ⊤) (hb : p ≠ ⊥) :
    ∃ (i : Fin m) (xs : Fin (arity i) → Behavior), constructorValue i (List.ofFn xs).reverse ≤ p := by
  obtain ⟨v, hv, hl, hn⟩ := raw_fixed_context_density hraw ht Context.hole hb
  exact constructorJoin_induct hv (P := fun v => v ≤ p → v ≠ ⊥ → _)
    (fun _ h => False.elim (h rfl)) (fun i xs hl _ => ⟨i, xs, hl⟩)
    (fun {v w} h₁ h₂ hl hn => by
      by_cases hb : v = ⊥
      · exact h₂ (le_sup_right.trans hl) (fun h => hn (by rw [hb, h, sup_idem]))
      · exact h₁ (le_sup_left.trans hl) hb) hl hn

private theorem le_rebuild_of_only_tag {m : Nat} {arity : Fin m → Nat} {p : Behavior}
    (hraw : app (raw arity) p = p) (ht : p ≠ ⊤) (i : Fin m)
    (hs : ∀ j (xs : Fin (arity j) → Behavior),
      constructorValue j (List.ofFn xs).reverse ≤ p → j = i) : p ≤ rebuild arity i p := by
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨v, hv, hl, hn⟩ := raw_fixed_context_density hraw ht c hc
  have hbound : v ≤ rebuild arity i p :=
    constructorJoin_induct hv (P := fun v => v ≤ p → v ≤ rebuild arity i p) (fun _ => _root_.bot_le)
      (fun j xs hl => by
        have hji := hs j xs hl
        subst j
        exact constructor_le_rebuild i xs hl)
      (fun h₁ h₂ hl => sup_le (h₁ (le_sup_left.trans hl)) (h₂ (le_sup_right.trans hl))) hl
  intro hz
  exact hn (((c.act_mono hbound).trans_eq hz).antisymm _root_.bot_le)

private theorem constructor_ne_bot {m : Nat} {arity : Fin m → Nat} (i : Fin m)
    (xs : Fin (arity i) → Behavior) : constructorValue i (List.ofFn xs).reverse ≠ ⊥ := by
  intro hb
  have he := constructorValue_apply i (List.ofFn xs).reverse (fun _ => ⊤)
  rw [hb, applyList_bot, applyList_top] at he
  exact Observation.Behavior.bot_ne_top he

private theorem nonTop_exact {m : Nat} {arity : Fin m → Nat} {p : Behavior}
    (hraw : app (raw arity) p = p) (hd : app (disambiguator arity) p ≤ p)
    (ht : p ≠ ⊤) :
    (1 < m ∧ p = ⊥) ∨
      ∃ (i : Fin m) (xs : Fin (arity i) → Behavior), p = constructorValue i (List.ofFn xs).reverse := by
  by_cases hz : m = 0
  · simp only [disambiguator_apply, hz, ↓reduceIte, top_le_iff] at hd
    exact False.elim (ht hd)
  by_cases ho : m = 1
  · let i : Fin m := ⟨0, by omega⟩
    have he : app (disambiguator arity) p = rebuild arity i p := by
      simp [disambiguator_apply, ho, i]
    rw [he] at hd
    have hl := le_rebuild_of_only_tag hraw ht i (fun j _ _ => by ext; dsimp [i]; omega)
    exact Or.inr ⟨i, _, hl.antisymm hd⟩
  by_cases hb : p = ⊥
  · exact Or.inl ⟨by omega, hb⟩
  obtain ⟨i, xs, hi⟩ := exists_constructor_le_of_nonbot hraw ht hb
  rw [disambiguator_apply] at hd
  simp only [ite_eq_right hz, dite_eq_right ho] at hd
  have hs : rebuild arity i p ⊔ otherTag i p ≤ p := by
    have hl := dispatch_mono hi (fun j => constant (arity j) (rebuild arity j p ⊔ otherTag j p))
    rw [dispatch_rebuild_constructor] at hl
    exact hl.trans hd
  have hl := le_rebuild_of_only_tag hraw ht i (fun j ys hj => by
    by_contra hji
    have h := dispatch_mono hj (fun k => if k = i then ⊥ else ⊤)
    change otherTag i (constructorValue j (List.ofFn ys).reverse) ≤ otherTag i p at h
    rw [otherTag_constructor, ite_eq_right hji] at h
    exact ht (_root_.le_top.antisymm (h.trans (le_sup_right.trans hs))))
  exact Or.inr ⟨i, _, hl.antisymm (le_sup_left.trans hs)⟩

/-- The exact cast admits top and individual constructors. It also admits
bottom precisely for signatures with at least two tags. -/
theorem exact_fixed_iff {m : Nat} (arity : Fin m → Nat) (p : Behavior) :
    app (Algebra.denote (exactTerm arity)) p = p ↔
      p = ⊤ ∨ (1 < m ∧ p = ⊥) ∨
        ∃ (i : Fin m) (xs : Fin (arity i) → Behavior), p = constructorValue i (List.ofFn xs).reverse := by
  rw [denote_exactTerm, intersection_fixed_iff]
  constructor
  · rintro ⟨hr, hd⟩
    by_cases ht : p = ⊤
    · exact Or.inl ht
    · exact Or.inr (nonTop_exact (hr.antisymm (raw_extensive _ _)) hd ht)
  · rintro (rfl | ⟨hm, rfl⟩ | ⟨i, xs, rfl⟩)
    · exact ⟨_root_.le_top, _root_.le_top⟩
    · refine ⟨((cast arity).fixed_of_natural (Natural.bot _)).le, ?_⟩
      have hz : m ≠ 0 := by omega
      have ho : m ≠ 1 := by omega
      simp [disambiguator_apply, hz, ho, dispatch, applyList_bot]
    · exact ⟨(constructorValue_fixed i _ (by simp)).le, (disambiguator_constructor i xs).le⟩

theorem exact_fixed_bot_iff {m : Nat} (arity : Fin m → Nat) :
    app (Algebra.denote (exactTerm arity)) ⊥ = ⊥ ↔ 1 < m := by
  rw [exact_fixed_iff]
  constructor
  · rintro (h | ⟨hm, _⟩ | ⟨i, xs, h⟩)
    · exact False.elim (Observation.Behavior.bot_ne_top h)
    · exact hm
    · exact False.elim (constructor_ne_bot i xs h.symm)
  · intro hm
    exact Or.inr (Or.inl ⟨hm, rfl⟩)

private theorem constructor_tag_unique {m : Nat} {a : Fin m → Nat} {i j : Fin m}
    (xs : Fin (a i) → Behavior) (ys : Fin (a j) → Behavior)
    (h : constructorValue i (List.ofFn xs).reverse ≤ constructorValue j (List.ofFn ys).reverse) :
    i = j := by
  by_contra hij
  have ht := dispatch_mono h (fun k => if k = j then Bot.bot else Top.top)
  change otherTag j _ ≤ otherTag j _ at ht
  rw [otherTag_constructor, otherTag_constructor, ite_eq_right hij, ite_eq_left rfl] at ht
  exact not_le_of_gt bot_lt_top ht

private theorem constructor_fields_mono {m : Nat} {a : Fin m → Nat} (i : Fin m)
    {xs ys : Fin (a i) → Behavior} (h : ∀ k, xs k ≤ ys k) :
    constructorValue i (List.ofFn xs).reverse ≤ constructorValue i (List.ofFn ys).reverse := by
  apply le_of_applyList_fin m
  intro env
  rw [constructorValue_apply, constructorValue_apply]
  apply applyList_mono₂ le_rfl
  exact (ReadbackScope.forall₂_reverse_ofFn _ _ _).mpr h

private theorem constructor_field_le {m : Nat} {a : Fin m → Nat} (i : Fin m)
    (xs ys : Fin (a i) → Behavior) (k : Fin (a i))
    (h : constructorValue i (List.ofFn xs).reverse ≤ constructorValue i (List.ofFn ys).reverse) :
    xs k ≤ ys k := by
  rw [← project_constructor i xs k, ← project_constructor i ys k]
  exact dispatch_mono h _

private theorem exactClosure {m : Nat} (a : Fin m → Nat) :
    TypeConstruction.IsClosure (Algebra.denote (exactTerm a)) := by
  rw [denote_exactTerm]
  exact closure_intersection _ _

/-- An exact cast merges a join of same-tag constructors field by field. -/
theorem exact_join_same {m : Nat} (a : Fin m → Nat) (i : Fin m)
    (xs ys : Fin (a i) → Behavior) :
    app (Algebra.denote (exactTerm a))
        (constructorValue i (List.ofFn xs).reverse ⊔ constructorValue i (List.ofFn ys).reverse) =
      constructorValue i (List.ofFn (fun k => xs k ⊔ ys k)).reverse := by
  let t : Behavior := Algebra.denote (exactTerm a)
  let x := constructorValue i (List.ofFn xs).reverse
  let y := constructorValue i (List.ofFn ys).reverse
  let merged := constructorValue i (List.ofFn (fun k => xs k ⊔ ys k)).reverse
  let p := app t (x ⊔ y)
  have hp := (exactClosure a).idempotent (x ⊔ y)
  have hm : app t merged = merged :=
    (exact_fixed_iff a merged).mpr (Or.inr (Or.inr ⟨i, _, rfl⟩))
  have hpx : x ≤ p := le_sup_left.trans ((exactClosure a).extensive _)
  have hpy : y ≤ p := le_sup_right.trans ((exactClosure a).extensive _)
  have hpm : p ≤ merged := (app_mono le_rfl (sup_le
    (constructor_fields_mono i (fun _ => le_sup_left))
    (constructor_fields_mono i (fun _ => le_sup_right)))).trans_eq hm
  apply hpm.antisymm
  rcases (exact_fixed_iff a p).mp hp with ht | hb | ⟨j, zs, hz⟩
  · exact ht ▸ _root_.le_top
  · exact False.elim (constructor_ne_bot i xs ((hpx.trans_eq hb.2).antisymm _root_.bot_le))
  · have hj := constructor_tag_unique xs zs (hpx.trans_eq hz)
    subst j
    rw [hz]
    exact constructor_fields_mono i (fun k =>
      sup_le (constructor_field_le i xs zs k (hpx.trans_eq hz))
        (constructor_field_le i ys zs k (hpy.trans_eq hz)))

/-- An exact cast sends a join of different tags to the greatest behavior. -/
theorem exact_join_mixed {m : Nat} (a : Fin m → Nat) {i j : Fin m} (hij : i ≠ j)
    (xs : Fin (a i) → Behavior) (ys : Fin (a j) → Behavior) :
    app (Algebra.denote (exactTerm a))
        (constructorValue i (List.ofFn xs).reverse ⊔ constructorValue j (List.ofFn ys).reverse) =
      Top.top := by
  let t : Behavior := Algebra.denote (exactTerm a)
  let x := constructorValue i (List.ofFn xs).reverse
  let y := constructorValue j (List.ofFn ys).reverse
  let p := app t (x ⊔ y)
  have hp := (exactClosure a).idempotent (x ⊔ y)
  have hpx : x ≤ p := le_sup_left.trans ((exactClosure a).extensive _)
  have hpy : y ≤ p := le_sup_right.trans ((exactClosure a).extensive _)
  rcases (exact_fixed_iff a p).mp hp with ht | hb | ⟨k, zs, hz⟩
  · exact ht
  · exact False.elim (constructor_ne_bot i xs ((hpx.trans_eq hb.2).antisymm _root_.bot_le))
  · exact False.elim (hij ((constructor_tag_unique xs zs (hpx.trans_eq hz)).trans
      (constructor_tag_unique ys zs (hpy.trans_eq hz)).symm))

end Hstar.Polynomial
