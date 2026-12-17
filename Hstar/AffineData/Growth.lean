module

public import Hstar.AffineData.Basis
public import Mathlib.Order.Bounds.Defs
public import Hstar.LambdaSubstitution
import Hstar.LambdaKappa.EagerSize

/-!
# Affine terms form the largest hereditary family with subexponential expansion

Measure expanded trees before simplification or sharing. A stage plugs an
argument into one free variable or applies the term to the argument,
distributing a head join once. Even testing one repeated stage at a time
suffices to force a linear bound for arbitrary sequences of stages.
-/

@[expose] public section

namespace Hstar.AffineData

open LambdaKappa
open Observation (Behavior)

/-- A named slot substitutes for a free input. The anonymous slot supplies
the next argument, exposing one layer of nondeterministic choice. -/
def plug {n} (t : LambdaKappa n) (slot : Option (Fin n)) (x : LambdaKappa n) : LambdaKappa n :=
  match slot with
  | some v => t.subst fun i => if v = i then x else .var i
  | none => match t with
    | .join f g => .join (.app f x) (.app g x)
    | _ => .app t x

theorem denote_plug {n} (env : Fin n → Behavior) (t : LambdaKappa n)
    (slot : Option (Fin n)) (x : LambdaKappa n) :
    denote env (plug t slot x) = match slot with
      | some v => denote (fun i => if v = i then denote env x else env i) t
      | none => Behavior.app (denote env t) (denote env x) := by
  cases slot with
  | some v =>
    simp only [plug, denote_subst]
    apply congrArg (fun e => denote e t)
    funext i
    split <;> rfl
  | none =>
    cases t with
    | join f g => simp only [plug, denote_join, Observation.Behavior.sup_app]; rfl
    | _ => rfl

private theorem plug_size {n} (t x : LambdaKappa n) (v : Fin n) :
    nodes (plug t (some v) x) = nodes t + varCount v t * (nodes x - 1) := by
  apply nodes_subst_single
  intro i
  split
  · have := nodes_pos x
    omega
  · rfl

/-- An affine stage adds at most its own size and one application. -/
theorem plug_linear {n} {t : LambdaKappa n} (ht : IsAffine t)
    (slot : Option (Fin n)) (x : LambdaKappa n) :
    nodes (plug t slot x) ≤ nodes x + (nodes t + 1) := by
  cases slot with
  | some v =>
    rw [plug_size]
    have h := Nat.mul_le_mul_right (nodes x - 1) (ht.varCount_le_one v)
    rw [Nat.one_mul] at h
    omega
  | none =>
    have step (u : LambdaKappa n) : nodes (.app u x) ≤ nodes x + (nodes u + 1) := by
      change 1 + nodes u + nodes x ≤ _
      omega
    cases t with
    | join => exact ht.elim
    | _ => exact step _

/-- Arbitrary compositions have additive overhead in the total input size. -/
theorem chain_linear {n} (stages : List (LambdaKappa n × Option (Fin n)))
    (h : ∀ s ∈ stages, IsAffine s.1) (x : LambdaKappa n) :
    nodes (stages.foldl (fun y s => plug s.1 s.2 y) x) ≤
      nodes x + (stages.map (fun s => nodes s.1 + 1)).sum := by
  induction stages generalizing x with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine Nat.le_trans (ih (fun a ha => h a (by simp [ha])) _) ?_
    have := plug_linear (h s (by simp)) s.2 x
    omega

/-- Repeatedly use the same template and slot, starting with a two-node
constant function. Only the expanded tree is passed to the next stage. -/
def expand {n} (t : LambdaKappa n) (slot : Option (Fin n)) : Nat → LambdaKappa n
  | 0 => .kon .bot
  | k + 1 => plug t slot (expand t slot k)

/-- For every block length r, sizes up to stage r*k are bounded by a
constant times 2^k. This tests exponential rates arbitrarily close to one. -/
def Subexponential {n} (t : LambdaKappa n) : Prop :=
  ∀ slot (r : Nat), ∃ c : Nat, ∀ k j : Nat, j ≤ r * k →
    nodes (expand t slot j) ≤ c * 2 ^ k

private theorem pow_bound (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem subexponential_of_affine {n} {t : LambdaKappa n} (ht : IsAffine t) :
    Subexponential t := by
  intro slot r
  have aux (j : Nat) : nodes (expand t slot j) ≤ 2 + j * (nodes t + 1) := by
    induction j with
    | zero => change 2 ≤ 2 + _; omega
    | succ j ih =>
      rw [expand, Nat.succ_mul]
      refine Nat.le_trans (plug_linear ht slot _) ?_
      omega
  refine ⟨2 + r * (nodes t + 1), fun k j hj => Nat.le_trans (aux j) ?_⟩
  have h := pow_bound k
  have h' := Nat.mul_le_mul_right (nodes t + 1) (Nat.le_trans hj (Nat.mul_le_mul_left r (Nat.le_of_lt h)))
  rw [Nat.add_mul, Nat.mul_right_comm r (nodes t + 1)]
  omega

private theorem no_doubling {n} {t : LambdaKappa n} (h : Subexponential t)
    (slot : Option (Fin n)) (hd : ∀ x, 2 * (nodes x - 1) ≤ nodes (plug t slot x) - 1) :
    False := by
  have lower (j : Nat) : 2 ^ j ≤ nodes (expand t slot j) - 1 := by
    induction j with
    | zero => exact Nat.le_refl 1
    | succ j ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, expand]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (hd _)
  obtain ⟨c, hc⟩ := h slot 2
  have ub := hc c (2 * c) (Nat.le_refl _)
  have lb := lower (2 * c)
  rw [Nat.two_mul, Nat.pow_add] at lb
  rw [Nat.two_mul] at ub
  have := Nat.mul_lt_mul_of_pos_right (pow_bound c) (Nat.two_pow_pos c)
  omega

/-- Membership is inherited by both children and through either binder,
where opening a lambda makes its argument a free input. -/
def Hereditary (s : ∀ n, LambdaKappa n → Prop) : Prop :=
  (∀ {n} (f x : LambdaKappa n), s n (.app f x) → s n f ∧ s n x) ∧
  (∀ {n} (f x : LambdaKappa n), s n (.join f x) → s n f ∧ s n x) ∧
  (∀ {n} (b : LambdaKappa (n + 1)), s n (.lam b) → s (n + 1) b) ∧
  (∀ {n} (b : LambdaKappa n), s n (.kon b) → s n b)

/-- Test each member of a hereditary family in isolation. -/
def Admissible (s : ∀ n, LambdaKappa n → Prop) : Prop :=
  Hereditary s ∧ ∀ n t, s n t → Subexponential t

theorem admissible_affine : Admissible (fun _ => IsAffine) :=
  ⟨⟨fun _ _ h => ⟨h.1, h.2.1⟩, fun _ _ h => h.elim, fun _ h => h, fun _ h => h⟩,
    fun _ _ => subexponential_of_affine⟩

theorem Admissible.affine {s} (hs : Admissible s) {n} {t : LambdaKappa n}
    (ht : s n t) : IsAffine t := by
  induction t with
  | var | top | bot => trivial
  | lam b ih => exact ih (hs.1.2.2.1 b ht)
  | kon b ih => exact ih (hs.1.2.2.2 b ht)
  | join f x =>
    exfalso
    apply no_doubling (hs.2 _ _ ht) none
    intro a
    change 2 * (nodes a - 1) ≤ 1 + (1 + nodes f + nodes a) + (1 + nodes x + nodes a) - 1
    omega
  | app f x hf hx =>
    obtain ⟨u, v⟩ := hs.1.1 f x ht
    refine ⟨hf u, hx v, fun i => ?_⟩
    by_contra h
    apply no_doubling (hs.2 _ _ ht) (some i)
    intro a
    rw [plug_size]
    have hh : 2 ≤ varCount i (.app f x) := by change 2 ≤ varCount i f + varCount i x; omega
    have := Nat.mul_le_mul_right (nodes a - 1) hh
    have := nodes_pos (.app f x)
    omega

/-- A behavior is affine exactly when it has a representative in some
hereditary family with subexponential expansion. -/
theorem affine_iff_subexponential (x : Behavior) :
    Affine x ↔ ∃ s, Admissible s ∧ ∃ t, s 0 t ∧ denote Fin.elim0 t = x := by
  rw [affine_iff]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨_, admissible_affine, t, ht, he⟩
  · rintro ⟨_, hs, t, ht, he⟩
    exact ⟨t, hs.affine ht, he⟩

/-- Pointwise inclusion of scoped families. No closure under composition
is assumed of competing families. -/
theorem greatest_affine :
    IsGreatest {s | Admissible s} (fun _ => IsAffine) :=
  ⟨admissible_affine, fun _ hs _ _ ht => Admissible.affine hs ht⟩

/-- All behaviors in a set must have spellings in one common family. -/
def Representable (d : Set Behavior) : Prop :=
  ∃ s, Admissible s ∧ ∀ x ∈ d, ∃ t, s 0 t ∧ denote Fin.elim0 t = x

theorem greatest_behaviors :
    IsGreatest {d | Representable d} {x | Affine x} := by
  constructor
  · exact ⟨_, admissible_affine, fun x => (affine_iff x).mp⟩
  · rintro d ⟨s, hs, rep⟩ x hx
    exact (affine_iff_subexponential x).mpr ⟨s, hs, rep x hx⟩

end Hstar.AffineData
