module

public import Hstar.Hereditary.Casts
public import Hstar.Hereditary.ProbeStacks
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! List forms of the hereditary action and the logical relation. -/

@[expose] public section

namespace Hstar.Hereditary.Forwarding

open Observation (Behavior)
open Observation.Behavior

def domains : TypeCode → List TypeCode
  | .atom _ => []
  | .arrow a b => a :: domains b

def typeSize : TypeCode → Nat
  | .atom _ => 0
  | .arrow a b => typeSize a + typeSize b + 1

theorem domains_length_le (t : TypeCode) : (domains t).length ≤ typeSize t := by
  induction t with
  | atom => exact le_rfl
  | arrow a b _ ih =>
    simp only [domains, typeSize, List.length_cons]
    omega

theorem domain_size_lt {a b : TypeCode} (h : a ∈ domains b) : typeSize a < typeSize b := by
  induction b with
  | atom => cases h
  | arrow u v _ ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · simp only [typeSize]; omega
    · have := ih ha
      simp only [typeSize]; omega

inductive RelatedArgs (s : Behavior) : List TypeCode → List Behavior → List Behavior → Prop
  | nil : RelatedArgs s [] [] []
  | cons {t : TypeCode} {ts : List TypeCode} {x y : Behavior} {xs ys : List Behavior} :
      Rel s t x y → RelatedArgs s ts xs ys → RelatedArgs s (t :: ts) (x :: xs) (y :: ys)

theorem RelatedArgs.lengths {s : Behavior} {ts : List TypeCode} {xs ys : List Behavior}
    (h : RelatedArgs s ts xs ys) : xs.length = ts.length ∧ ys.length = ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem rel_iff_args (s : Behavior) (t : TypeCode) (x y : Behavior) :
    Rel s t x y ↔ ∀ xs ys, RelatedArgs s (domains t) xs ys →
      Rel s (.atom ()) (applyList x xs) (applyList y ys) := by
  induction t generalizing x y with
  | atom a =>
    cases a
    refine ⟨fun h _ _ hargs => ?_, fun h => h [] [] .nil⟩
    cases hargs
    exact h
  | arrow a b _ ih =>
    constructor
    · intro h xs ys hr
      cases hr with
      | cons ha hb => exact (ih _ _).mp (h _ _ ha) _ _ hb
    · intro h u v huv
      apply (ih _ _).mpr
      intro xs ys hxs
      exact h (u :: xs) (v :: ys) (.cons huv hxs)

def rMap (r s : Behavior) (t : TypeCode) (x : Behavior) : Behavior := app (action t r s).1 x
def sMap (r s : Behavior) (t : TypeCode) (x : Behavior) : Behavior := app (action t r s).2 x

theorem rMap_args (r s : Behavior) (t : TypeCode) (x : Behavior) (xs : List Behavior)
    (h : xs.length = (domains t).length) :
    applyList (rMap r s t x) xs = app r (applyList x (List.zipWith (sMap r s) (domains t) xs)) := by
  induction t generalizing x xs with
  | atom a => obtain rfl := List.length_eq_zero_iff.mp h; rfl
  | arrow a b _ ih =>
    cases xs with
    | nil => cases h
    | cons u xs =>
      change applyList (app (app (action (.arrow a b) r s).1 x) u) xs = _
      rw [action_retract_apply]
      exact ih (app x (sMap r s a u)) xs (Nat.succ.inj h)

theorem sMap_args (r s : Behavior) (t : TypeCode) (x : Behavior) (xs : List Behavior)
    (h : xs.length = (domains t).length) :
    applyList (sMap r s t x) xs = app s (applyList x (List.zipWith (rMap r s) (domains t) xs)) := by
  induction t generalizing x xs with
  | atom a => obtain rfl := List.length_eq_zero_iff.mp h; rfl
  | arrow a b _ ih =>
    cases xs with
    | nil => cases h
    | cons u xs =>
      change applyList (app (app (action (.arrow a b) r s).2 x) u) xs = _
      rw [action_section_apply]
      exact ih (app x (rMap r s a u)) xs (Nat.succ.inj h)

def rProbe {p : Layout} (rank : Nat) (t : TypeCode) (x : Behavior) : Behavior :=
  rMap (retract (p := p) rank) (sectionMap (p := p) rank) t x

def sProbe {p : Layout} (rank : Nat) (t : TypeCode) (x : Behavior) : Behavior :=
  sMap (retract (p := p) rank) (sectionMap (p := p) rank) t x

def typedEntry (p : Layout) (rank : Nat) (t : TypeCode) (x : Behavior) : Encoded p where
  value := sProbe (p := p) rank t x
  arity := (domains t).length
  rank := rank + 1
  tag := none
  marker_arity h := False.elim (h rfl)
  payload xs := applyList x (List.zipWith (rProbe (p := p) rank) (domains t) xs)
  apply_exact xs h := sMap_args _ _ t x xs h

theorem rProbe_args {p : Layout} (rank : Nat) (t : TypeCode) (x : Behavior) (xs : List Behavior)
    (h : xs.length = (domains t).length) :
    applyList (rProbe (p := p) rank t x) xs =
      observe (p := p) rank none (applyList x (List.zipWith (sProbe (p := p) rank) (domains t) xs)) :=
  rMap_args _ _ t x xs h

/-- Change the types of a prefix of a related argument list. -/
theorem RelatedArgs.map_prefix {s : Behavior} {src : List TypeCode} {xs ys : List Behavior}
    (h : RelatedArgs s src xs ys) (dst : List TypeCode) (hlen : dst.length ≤ src.length)
    (enc dec : TypeCode → Behavior → Behavior)
    (hchange : ∀ a ∈ src, ∀ b ∈ dst, ∀ x y, Rel s a x y → Rel s b x (dec b (enc a y))) :
    RelatedArgs s dst (xs.take dst.length) (List.zipWith dec dst (List.zipWith enc src ys)) := by
  induction h generalizing dst with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    exact .nil
  | @cons a as x y xs ys hxy ht ih =>
    cases dst with
    | nil => exact .nil
    | cons b bs =>
      exact .cons (hchange a (by simp) b (by simp) x y hxy)
        (ih bs (Nat.le_of_succ_le_succ hlen)
          (fun a ha b hb x y hxy => hchange a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) x y hxy))

/-- Compare a typed variable at a different expected type. A wrong arity
raises it, and matching spines recurse on strictly smaller domain types. -/
theorem rel_probe_variable {p : Layout} (rank limit : Nat) (w : Fin p.worlds)
    (hwidth : limit ≤ p.width) (s : Behavior) (a b : TypeCode) (x y : Behavior)
    (ha : typeSize a ≤ limit) (hb : typeSize b ≤ limit)
    (h : Rel s a x y) : Rel s b x (rProbe (p := p) rank b (sProbe (p := p) rank a y)) := by
  apply (rel_iff_args s b _ _).mpr
  intro xs ys hs
  rw [rProbe_args _ _ _ _ hs.lengths.2]
  let zs := List.zipWith (sProbe (p := p) rank) (domains b) ys
  let e := typedEntry p rank a y
  let l := (domains a).length
  have hl : l ≤ p.width := (domains_length_le a).trans (ha.trans hwidth)
  have hz : zs.length = (domains b).length := by simp [zs, hs.lengths.2]
  have hzw : zs.length ≤ p.width := hz.le.trans ((domains_length_le b).trans (hb.trans hwidth))
  change Rel s (.atom ()) (applyList x xs) (observe rank none (applyList e.value zs))
  by_cases he : zs.length = l
  · have hh : RelatedArgs s (domains a) xs
        (List.zipWith (rProbe (p := p) rank) (domains a) zs) := by
      have hm := hs.map_prefix (domains a) (by omega) (sProbe (p := p) rank) (rProbe (p := p) rank)
        (fun c hc d hd u v huv => rel_probe_variable rank limit w hwidth s c d u v
          ((domain_size_lt hc).le.trans hb) ((domain_size_lt hd).le.trans ha) huv)
      rwa [List.take_of_length_le (by rw [hs.lengths.1]; omega)] at hm
    have hr := (rel_iff_args s a x y).mp h _ _ hh
    apply Rel.mono (t := .atom ()) hr le_rfl
    have hv := e.apply_exact zs he
    rw [hv]
    apply le_trans ?_ (observe_lower rank none _ w)
    rw [probeStack, packet_apply]
    exact le_sup_left
  · have hw : 0 + e.arity ≤ p.width := by change 0 + l ≤ p.width; omega
    have hne : zs.length ≠ 0 + e.arity := by change zs.length ≠ 0 + l; omega
    have ht := e.unaligned zs rank w none 0 hw hzw hne
    simp only [List.drop_zero] at ht
    rw [show observe rank none (applyList e.value zs) = ⊤ from
      _root_.le_top.antisymm (ht.ge.trans (observe_lower rank none _ w))]
    exact Rel.top _ _ _
termination_by typeSize a + typeSize b
decreasing_by
  have hc' := domain_size_lt hc
  have hd' := domain_size_lt hd
  omega

end Hstar.Hereditary.Forwarding
