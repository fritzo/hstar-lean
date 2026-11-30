module

public import Hstar.Hereditary.Probes
import Hstar.ArgumentMasks
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! Stack alignment, clock rejection, and exposed packet heads. -/

@[expose] public section

namespace Hstar.Hereditary.Forwarding

open Observation (Behavior)
open Observation.Behavior

def markers {p : Layout} (rank : Nat) (w : Fin p.worlds) : List Behavior :=
  (List.ofFn (marker p rank w)).reverse

theorem markers_length {p : Layout} (rank : Nat) (w : Fin p.worlds) :
    (markers rank w).length = p.width := by
  simp [markers]

theorem probeStack_length {p : Layout} (rank : Nat) (w : Fin p.worlds) (target : p.Label) :
    (probeStack rank w target).length = 3 * p.width + 3 := by
  simp [probeStack, stack, clockStack]
  omega

theorem marker_getElem? {p : Layout} (rank : Nat) (w : Fin p.worlds) (j : Fin p.width) :
    (markers rank w)[j.val]? = some (marker p rank w j.rev) := by
  simp [markers, reverse_ofFn_eq, j.isLt]

theorem probe_getElem? {p : Layout} (rank : Nat) (w : Fin p.worlds) (target : p.Label)
    (j : Fin p.width) :
    (probeStack rank w target)[j.val]? = some (marker p rank w j.rev) := by
  change (markers rank w ++ clockStack p.width ++ _)[j.val]? = _
  rw [List.append_assoc, List.getElem?_append_left (by rw [markers_length]; exact j.isLt),
    marker_getElem?]

private theorem clock_get_top (n i : Nat) (hi : i ≤ 2 * n) (hne : i ≠ n) :
    (clockStack n)[i]? = some (⊤ : Behavior) := by
  by_cases hl : i < n
  · rw [clockStack, List.append_assoc, List.getElem?_append_left (by simpa using hl),
      List.getElem?_replicate]
    simp [hl]
  · have hg : n < i := by omega
    have h := List.getElem?_append_right (l₁ := List.replicate n (⊤ : Behavior) ++ [⊥])
      (l₂ := List.replicate n (⊤ : Behavior)) (i := i) (by simp; omega)
    rw [clockStack, h, List.length_append, List.length_replicate, List.length_singleton,
      List.getElem?_replicate]
    simp only [ite_eq_left_iff]
    intro hz
    omega

private theorem probe_get_clock_top {p : Layout} (rank : Nat) (w : Fin p.worlds) (target : p.Label)
    (i : Nat) (h₁ : p.width ≤ i) (h₂ : i ≤ 3 * p.width) (hne : i ≠ 2 * p.width) :
    (probeStack rank w target)[i]? = some (⊤ : Behavior) := by
  change (markers rank w ++ clockStack p.width ++ _)[i]? = _
  rw [List.getElem?_append_left (by simp [markers_length, clockStack]; omega),
    List.getElem?_append_right (by rwa [markers_length]), markers_length]
  exact clock_get_top _ _ (by omega) (by omega)

private theorem constant_div_top (n : Nat) (xs : List Behavior) (h : xs[n]? = some ⊤) :
    applyList (Polynomial.constant n div) xs = ⊤ := by
  have hlt : n < xs.length := (List.getElem?_eq_some_iff.mp h).choose
  have hhead : (xs.drop n)[0]? = some ⊤ := by simpa [List.getElem?_drop] using h
  cases hd : xs.drop n with
  | nil => rw [hd] at hhead; cases hhead
  | cons y ys =>
    have hy : y = (⊤ : Behavior) := by simpa [hd] using hhead
    have he := Polynomial.apply_constant_prefix n div (xs.take n) (xs.drop n)
      (by simp [Nat.min_eq_left hlt.le])
    rw [List.take_append_drop] at he
    rw [he, hd, hy, applyList, div_top, applyList_top]

theorem packet_shifted_top {p : Layout} (guard : p.Table) (tag target : p.Label) (x : Behavior)
    (rank : Nat) (w : Fin p.worlds) (front : List Behavior) (k : Nat)
    (hf : front.length ≤ p.width) (hk : k ≤ p.width) (hne : front.length ≠ k) :
    applyList (packet guard tag x) (front ++ (probeStack rank w target).drop k) = ⊤ := by
  have hi : (front ++ (probeStack rank w target).drop k)[2 * p.width]? = some (⊤ : Behavior) := by
    rw [List.getElem?_append_right (by omega), List.getElem?_drop]
    exact probe_get_clock_top _ _ _ _ (by omega) (by omega) (by omega)
  apply _root_.le_top.antisymm
  rw [← constant_div_top _ _ hi]
  exact applyList_mono (packet_clock_le _ _ _) _

theorem aligned_stack {p : Layout} (rank : Nat) (w : Fin p.worlds) (target : p.Label)
    (front : List Behavior) (hf : front.length ≤ p.width) :
    ∃ fields : Fin p.width → Behavior,
      (List.ofFn fields).reverse = front ++ (markers rank w).drop front.length ∧
      front ++ (probeStack rank w target).drop front.length = stack fields w target := by
  let filled := front ++ (markers rank w).drop front.length
  have hlen : filled.length = p.width := by simp [filled, markers_length]; omega
  obtain ⟨fields, hfields⟩ := ReadbackScope.exists_reverse_ofFn filled hlen
  refine ⟨fields, hfields, ?_⟩
  change front ++ (markers rank w ++ clockStack p.width ++ _).drop front.length = _
  rw [List.append_assoc, List.drop_append_of_le_length (by rwa [markers_length])]
  simp only [stack, hfields, filled, List.append_assoc]

theorem aligned_field {p : Layout} {fields : Fin p.width → Behavior} {rest : List Behavior}
    (front : List Behavior) (hfields : (List.ofFn fields).reverse = front ++ rest)
    (j : Fin p.width) (x : Behavior) (hx : front[j.val]? = some x) : fields j.rev = x := by
  have h := congrArg (fun (xs : List Behavior) => xs[j.val]?) hfields
  rw [reverse_ofFn_eq, List.getElem?_ofFn, dite_eq_left j.isLt,
    List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hx).choose), hx] at h
  exact Option.some.inj h

structure Encoded (p : Layout) where
  value : Behavior
  arity : Nat
  rank : Nat
  tag : p.Label
  marker_arity : tag ≠ none → arity = 0
  payload : List Behavior → Behavior
  apply_exact : ∀ xs : List Behavior, xs.length = arity →
    applyList value xs = packet (guards p rank) tag (payload xs)

def markerEntry (p : Layout) (rank : Nat) (w : Fin p.worlds) (i : Fin p.width) : Encoded p where
  value := marker p rank w i
  arity := 0
  rank := rank
  tag := some (w, i)
  marker_arity _ := rfl
  payload _ := ⊥
  apply_exact xs hx := by
    have he := List.length_eq_zero_iff.mp hx
    subst xs
    exact marker_eq p rank w i

theorem Encoded.expose {p : Layout} (e : Encoded p) (xs : List Behavior)
    (rank : Nat) (w : Fin p.worlds) (target : p.Label) (k : Nat) (hk : k + e.arity ≤ p.width) :
    applyList (applyList e.value xs) ((probeStack rank w target).drop k) =
      applyList (packet (guards p e.rank) e.tag
        (e.payload ((xs ++ (probeStack rank w target).drop k).take e.arity)))
        (xs.drop e.arity ++ (probeStack rank w target).drop (k + (e.arity - xs.length))) := by
  let all := xs ++ (probeStack rank w target).drop k
  have hlen : e.arity ≤ all.length := by
    simp only [all, List.length_append, List.length_drop, probeStack_length]
    omega
  have hx := e.apply_exact (all.take e.arity) (by simp [Nat.min_eq_left hlen])
  rw [← applyList_append]
  change applyList e.value all = _
  conv_lhs => rw [← List.take_append_drop e.arity all, applyList_append, hx]
  rw [show all.drop e.arity =
    xs.drop e.arity ++ (probeStack rank w target).drop (k + (e.arity - xs.length)) by
      simp [all, List.drop_append, List.drop_drop]]

theorem Encoded.unaligned {p : Layout} (e : Encoded p) (xs : List Behavior)
    (rank : Nat) (w : Fin p.worlds) (target : p.Label) (k : Nat)
    (hk : k + e.arity ≤ p.width) (hx : xs.length ≤ p.width)
    (hne : xs.length ≠ k + e.arity) :
    applyList (applyList e.value xs) ((probeStack rank w target).drop k) = ⊤ := by
  rw [e.expose xs rank w target k hk]
  apply packet_shifted_top
  · rw [List.length_drop]; omega
  · omega
  · rw [List.length_drop]; omega

theorem Encoded.aligned {p : Layout} (e : Encoded p) (xs : List Behavior)
    (rank : Nat) (w : Fin p.worlds) (target : p.Label) (k : Nat)
    (hk : k + e.arity ≤ p.width) (hx : xs.length = k + e.arity) :
    ∃ fields : Fin p.width → Behavior,
      (List.ofFn fields).reverse = xs.drop e.arity ++ (markers rank w).drop k ∧
      applyList (applyList e.value xs) ((probeStack rank w target).drop k) =
        answer target e.tag (e.payload (xs.take e.arity)) ⊔ guardValue (guards p e.rank) w fields := by
  rw [e.expose xs rank w target k hk]
  have hl : (xs.drop e.arity).length = k := by rw [List.length_drop]; omega
  obtain ⟨fields, hfields, he⟩ := aligned_stack rank w target (xs.drop e.arity) (hl ▸ by omega)
  rw [hl] at hfields he
  refine ⟨fields, hfields, ?_⟩
  have hd : e.arity - xs.length = 0 := by omega
  rw [hd, Nat.add_zero, he, packet_apply, List.take_append_of_le_length (by omega)]

end Hstar.Hereditary.Forwarding
