module

public import Hstar.ABindFieldBoxes
import Hstar.BohmStrictness
import Hstar.ArgumentMasks
public import Hstar.PolynomialCasts

/-! Alignment and separation of field-storing sections and rigid markers. -/

public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

/-- A label's width reserves room for the observed arity shifts. Widths of
labels with index at most the budget lie within a factor of two. -/
inductive Label where
  | sec (a : Nat)
  | rigid (a : Nat)
  deriving DecidableEq

def Label.index : Label → Nat
  | .sec a => 2 * a
  | .rigid a => 2 * a + 1

@[simp] theorem Label.index_sec (a : Nat) : (Label.sec a).index = 2 * a := by simp only [Label.index]

@[simp] theorem Label.index_rigid (a : Nat) : (Label.rigid a).index = 2 * a + 1 := by simp only [Label.index]

theorem Label.index_injective : Function.Injective Label.index := by
  intro a b h
  cases a <;> cases b <;> simp [Label.index] at h ⊢ <;> omega

def Label.width (budget : Nat) (a : Label) : Nat := (2 * budget + 3) * (budget + a.index + 1)

theorem Label.width_gt (budget : Nat) (a : Label) : 2 * budget + 2 < a.width budget := by
  have h : (2 * budget + 3) * 1 ≤ (2 * budget + 3) * (budget + a.index + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.mul_one] at h
  change 2 * budget + 3 ≤ a.width budget at h
  omega

/-- Widths of labels with index at most the budget lie in a factor-two band,
with room for the observed arity shifts. -/
theorem Label.width_band {budget : Nat} (a b : Label) (ha : a.index ≤ budget) :
    a.width budget + 2 * budget + 2 < 2 * b.width budget := by
  have h1 : a.width budget ≤ (2 * budget + 3) * (2 * budget + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (2 * budget + 3) * (budget + 1) ≤ b.width budget :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : (2 * budget + 3) * (2 * budget + 1) + (2 * budget + 3) = 2 * ((2 * budget + 3) * (budget + 1)) := by
    rw [← Nat.mul_succ, show (2 * budget + 1).succ = 2 * (budget + 1) by omega, Nat.mul_left_comm]
  omega

theorem Label.width_separated {budget : Nat} {a b : Label} (hne : a ≠ b)
    {l r : Nat} (hl : l ≤ 2 * budget + 2) (hr : r ≤ 2 * budget + 2) :
    a.width budget + l ≠ b.width budget + r := by
  have ordered (a b : Label) (hi : a.index < b.index) (l r : Nat)
      (hl : l ≤ 2 * budget + 2) :
      a.width budget + l < b.width budget + r := by
    have hb := Nat.mul_le_mul_left (2 * budget + 3)
      (show budget + a.index + 1 + 1 ≤ budget + b.index + 1 by omega)
    rw [Nat.mul_add (2 * budget + 3) (budget + a.index + 1) 1, Nat.mul_one] at hb
    change a.width budget + (2 * budget + 3) ≤ b.width budget at hb
    omega
  have hi : a.index ≠ b.index := fun h => hne (Label.index_injective h)
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · exact Nat.ne_of_lt (ordered a b h l r hl)
  · exact Nat.ne_of_gt (ordered b a h r l hr)

/-- A uniform decoder followed by any safe tests sends TOP to TOP. -/
theorem decode_top (n : Nat) : app (decode n) ⊤ = ⊤ := by
  rw [decode_apply, applyList_top]

theorem pack_stack (n : Nat) (x k : Behavior) (fields tail : List Behavior)
    (hlen : fields.length = n) :
    applyList (app (pack n) x) (fields ++ k :: tail) =
      applyList (applyList (app k x) fields) tail := by
  obtain ⟨env, rfl⟩ := ReadbackScope.exists_reverse_ofFn fields hlen
  rw [← List.singleton_append, ← List.append_assoc, applyList_append, section_apply]

theorem pack_stack_top {n : Nat} (x : Behavior) (xs : List Behavior)
    (h : xs[n]? = some ⊤) : applyList (app (pack n) x) xs = ⊤ := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
  have ht := pack_stack n x ⊤ (xs.take n) (xs.drop (n + 1))
    (by simp [Nat.min_eq_left hlt.le])
  rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop, he,
    top_apply, applyList_top, applyList_top] at ht
  exact ht

theorem pack_stack_bot {n : Nat} (x : Behavior) (xs : List Behavior)
    (h : xs[n]? = some ⊥) : applyList (app (pack n) x) xs = ⊥ := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
  have ht := pack_stack n x ⊥ (xs.take n) (xs.drop (n + 1))
    (by simp [Nat.min_eq_left hlt.le])
  rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop, he,
    bot_apply, applyList_bot, applyList_bot] at ht
  exact ht

/-- A packed value remains observable until its selector slot is reached,
even if all pending arguments are BOT. -/
theorem packed_stack_ne_bot (n : Nat) (x : Behavior) (xs : List Behavior)
    (hlen : xs.length ≤ n) : applyList (app (pack n) x) xs ≠ ⊥ := by
  let fields := xs ++ List.replicate (n - xs.length) (⊤ : Behavior)
  have hfields : fields.length = n := by simp [fields, Nat.add_sub_of_le hlen]
  have h := pack_stack n x ⊤ fields [] hfields
  rw [top_apply, applyList_top, applyList_top] at h
  dsimp only [fields] at h
  rw [List.append_assoc, applyList_append] at h
  intro hz
  rw [hz, applyList_bot] at h
  exact _root_.bot_ne_top h

/-- With a nonempty stack still within width, the decoder of the same
width reaches a TOP selector before its payload selector. -/
theorem decode_packed_stack_eq_top (n : Nat) (x : Behavior) (xs : List Behavior)
    (hpos : 0 < xs.length) (hlen : xs.length ≤ n) :
    app (decode n) (applyList (app (pack n) x) xs) = ⊤ := by
  rw [decode_apply, ← applyList_append]
  apply pack_stack_top
  rw [List.getElem?_append_right hlen, List.getElem?_append_left (by simp; omega)]
  simp [show n - xs.length < n by omega]

def clock (initial : List Behavior) (kill live : Nat) : List Behavior :=
  initial ++ List.ofFn (fun i : Fin (max kill live + 1) =>
    if initial.length + i.val = kill then (⊥ : Behavior) else ⊤)

theorem clock_prefix (initial : List Behavior) (kill live : Nat) :
    (clock initial kill live).take initial.length = initial := by
  simp [clock]

theorem clock_kill (initial : List Behavior) (kill live : Nat) (hk : initial.length ≤ kill) :
    (clock initial kill live)[kill]? = some ⊥ := by
  have hi : kill - initial.length < max kill live + 1 := by omega
  rw [clock, List.getElem?_append_right hk, List.getElem?_ofFn, dite_eq_left hi]
  simp [Nat.add_sub_of_le hk]

theorem clock_live (initial : List Behavior) (kill live : Nat) (hl : initial.length ≤ live)
    (hne : live ≠ kill) : (clock initial kill live)[live]? = some ⊤ := by
  have hi : live - initial.length < max kill live + 1 := by omega
  rw [clock, List.getElem?_append_right hl, List.getElem?_ofFn, dite_eq_left hi]
  simp [Nat.add_sub_of_le hl, hne]

/-- Chronological field projection with an arbitrary finite discriminator. -/
def fieldSelectorAt (n : Nat) (i : Fin n) (d : Behavior) : Behavior :=
  app (Polynomial.post (n + 1) d)
    (Algebra.denote ((Hstar.Expr.var i.rev.castSucc : Hstar.Expr (Fin (n + 1))).abstractAll))

theorem fieldSelectorAt_def (n : Nat) (i : Fin n) (d : Behavior) :
    fieldSelectorAt n i d = app (Polynomial.post (n + 1) d)
      (Algebra.denote ((Hstar.Expr.var i.rev.castSucc : Hstar.Expr (Fin (n + 1))).abstractAll)) := by
  rw [fieldSelectorAt]

theorem fieldSelectorAt_apply (n : Nat) (i : Fin n) (d x : Behavior) (fields : List Behavior)
    (hlen : fields.length = n) (xi : Behavior) (hi : fields[i.val]? = some xi) :
    applyList (app (fieldSelectorAt n i d) x) fields = app d xi := by
  rw [fieldSelectorAt]
  change applyList (app (Polynomial.post (n + 1) d) _) (x :: fields) = _
  rw [Polynomial.post_apply _ _ _ _ (by simp [hlen])]
  obtain ⟨env, rfl⟩ := ReadbackScope.exists_reverse_ofFn fields hlen
  have he := Hstar.Expr.abstractAll_apply (.var i.rev.castSucc) (Fin.snoc env x)
  rw [reverse_ofFn_snoc] at he
  simp only [Algebra.eval, Fin.snoc_castSucc] at he
  rw [he]
  have hslot : ((List.ofFn env).reverse)[i.val]? = some (env i.rev) := by
    simp [reverse_ofFn_eq, i.isLt]
  rw [hi] at hslot
  rw [Option.some.inj hslot]

end Hstar.GenericABind
