module

public import Hstar.GenericABind.EtaReplay
public import Hstar.GenericABind.Scoped
public import Hstar.CostDemand
import Mathlib.Order.RelClasses
import Mathlib.Tactic.Widget.Calc

/-! Symbolic η arguments can replay any given concrete stack. Rounding
the other rigid names to TOP can only shorten concrete head demands. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation

def HeadExpr.retractionFree : HeadExpr Atom → Prop
  | .const _ => True
  | .var a => ∀ i, a ≠ .retract i
  | .app f x => retractionFree f ∧ retractionFree x

def HeadResult.retractionFree : HeadResult Atom → Prop
  | .top => True
  | .var a args => (∀ i, a ≠ .retract i) ∧ ∀ x ∈ args, HeadExpr.retractionFree x

theorem HeadResult.retractionFree_canExpose {h : HeadResult Atom}
    (hr : HeadResult.retractionFree h) : HeadResult.canExpose h := by
  cases h with
  | top => trivial
  | var a args => exact hr.1

private theorem retractionFree_cons {x : HeadExpr Atom} {xs : List (HeadExpr Atom)} :
    (∀ t ∈ x :: xs, HeadExpr.retractionFree t) ↔
      HeadExpr.retractionFree x ∧ ∀ t ∈ xs, HeadExpr.retractionFree t := by simp

theorem HeadExposure.retractionFree {t : HeadExpr Atom} {args : List (HeadExpr Atom)} {h : HeadResult Atom}
    (run : HeadExposure t args h) (ht : HeadExpr.retractionFree t)
    (hs : ∀ x ∈ args, HeadExpr.retractionFree x) : HeadResult.retractionFree h := by
  induction run with
  | top => trivial
  | var => exact ⟨ht, hs⟩
  | app run ih => exact ih ht.1 (retractionFree_cons.mpr ⟨ht.2, hs⟩)
  | constApp run ih => exact ih trivial (retractionFree_cons.mpr ⟨trivial, hs⟩)
  | s run ih =>
    rw [retractionFree_cons, retractionFree_cons, retractionFree_cons] at hs
    exact ih ⟨⟨hs.1, hs.2.2.1⟩, ⟨hs.2.1, hs.2.2.1⟩⟩ hs.2.2.2
  | k run ih =>
    rw [retractionFree_cons, retractionFree_cons] at hs
    exact ih hs.1 hs.2.2
  | i run ih =>
    rw [retractionFree_cons] at hs
    exact ih hs.1 hs.2
  | b run ih =>
    rw [retractionFree_cons, retractionFree_cons, retractionFree_cons] at hs
    exact ih ⟨hs.1, hs.2.1, hs.2.2.1⟩ hs.2.2.2
  | w run ih =>
    rw [retractionFree_cons, retractionFree_cons] at hs
    exact ih ⟨⟨hs.1, hs.2.1⟩, hs.2.1⟩ hs.2.2
  | jLeft run ih =>
    rw [retractionFree_cons, retractionFree_cons] at hs
    exact ih hs.1 hs.2.2
  | jRight run ih =>
    rw [retractionFree_cons, retractionFree_cons] at hs
    exact ih hs.2.1 hs.2.2

theorem etaNames_ofFn (next n : Nat) : etaNames next n = List.ofFn (fun i : Fin n => next + i.val) := by
  induction n generalizing next with
  | zero => rfl
  | succ n ih =>
    rw [etaNames, List.ofFn_succ, ih]
    congr 2
    funext i
    change next + 1 + i.val = next + (i.val + 1)
    omega

theorem etaNames_getElem? {next n i : Nat} (hi : i < n) :
    (etaNames next n)[i]? = some (next + i) := by
  rw [etaNames_ofFn, List.getElem?_ofFn]
  simp only [hi, dite_true]

theorem mem_etaNames {next n i : Nat} : i ∈ etaNames next n ↔ next ≤ i ∧ i < next + n := by
  rw [etaNames_ofFn, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    omega
  · rintro ⟨hl, hu⟩
    exact ⟨⟨i - next, by omega⟩, Nat.add_sub_of_le hl⟩

theorem etaArgs_getElem? {next n i : Nat} (hi : i < n) :
    (etaArgs next n)[i]? = some (.var (.rigid (next + i))) := by
  simp only [etaArgs, List.getElem?_map, etaNames_getElem? hi, Option.map_some]

theorem etaArgs_retractionFree (next n : Nat) (t : HeadExpr Atom) (ht : t ∈ etaArgs next n) :
    HeadExpr.retractionFree t := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  intro i hi
  cases hi

def etaEnvironment (base : Atom → Code) (next : Nat) (args : List Code) : Atom → Code
  | .rigid a =>
    if next ≤ a then (args[a - next]?).getD (base (.rigid a)) else base (.rigid a)
  | .sec a => base (.sec a)
  | .retract a => base (.retract a)

theorem etaEnvironment_agree (base : Atom → Code) (next : Nat) (args : List Code)
    (a : Atom) (ha : a.index < next) : etaEnvironment base next args a = base a := by
  cases a with
  | rigid a =>
    change a < next at ha
    simp only [etaEnvironment, Nat.not_le_of_lt ha, ite_false]
  | sec | retract => rfl

theorem etaEnvironment_rigid (base : Atom → Code) (next : Nat) (args : List Code)
    (i : Nat) (hi : i < args.length) :
    etaEnvironment base next args (.rigid (next + i)) = args[i] := by
  simp only [etaEnvironment, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem etaArgs_instantiate (base : Atom → Code) (next : Nat) (args : List Code) :
    (etaArgs next args.length).map (HeadExpr.instantiate (etaEnvironment base next args)) = args := by
  rw [etaArgs, etaNames_ofFn, List.map_ofFn, List.map_ofFn]
  calc
    _ = List.ofFn (fun i : Fin args.length => args[i.val]) := by
      congr 1
      funext i
      exact etaEnvironment_rigid base next args i.val i.isLt
    _ = args := List.ofFn_getElem

theorem HeadExpr.instantiate_congr_live {next : Nat} {t : HeadExpr Atom}
    (ht : LiveAt next (HeadExpr.toNominal t)) {u v : Atom → Code}
    (h : ∀ a, a.index < next → u a = v a) : t.instantiate u = t.instantiate v := by
  induction t with
  | const => rfl
  | var a => cases ht with | atom _ ha => exact h a ha
  | app f x hf hx =>
    cases ht with
    | app htf htx => exact congrArg₂ Code.app (hf htf) (hx htx)

def HeadExpr.roundAtoms (ns : List Nat) : HeadExpr Atom → HeadExpr Atom
  | .var (.rigid a) => if a ∈ ns then .const .top else .var (.rigid a)
  | .var a => .var a
  | .const c => .const c
  | .app f x => .app (roundAtoms ns f) (roundAtoms ns x)

theorem HeadExpr.roundAtoms_nominal (ns : List Nat) (t : HeadExpr Atom) :
    HeadExpr.toNominal (HeadExpr.roundAtoms ns t) = (HeadExpr.toNominal t).round ns := by
  induction t with
  | const => rfl
  | var a =>
    cases a with
    | rigid a => by_cases ha : a ∈ ns <;> simp [HeadExpr.roundAtoms, HeadExpr.toNominal, Expr.round, ha]
    | sec | retract => rfl
  | app f x hf hx => simp only [HeadExpr.roundAtoms, HeadExpr.toNominal, Expr.round, hf, hx]

theorem HeadExpr.roundAtoms_free {t : HeadExpr Atom} (h : HeadExpr.retractionFree t) (ns : List Nat) :
    HeadExpr.retractionFree (HeadExpr.roundAtoms ns t) := by
  induction t with
  | const => exact h
  | var a =>
    cases a with
    | rigid a =>
      unfold HeadExpr.roundAtoms
      split
      · trivial
      · exact h
    | sec | retract => exact h
  | app f x hf hx => exact ⟨hf h.1, hx h.2⟩

private def roundCodeEnv (ns : List Nat) (env : Atom → Code) : Atom → Code
  | .rigid a => if a ∈ ns then .top else env (.rigid a)
  | a => env a

private theorem HeadExpr.instantiate_roundAtoms (ns : List Nat) (t : HeadExpr Atom) (env : Atom → Code) :
    (HeadExpr.roundAtoms ns t).instantiate env = t.instantiate (roundCodeEnv ns env) := by
  induction t with
  | const => rfl
  | var a =>
    cases a with
    | rigid a => by_cases ha : a ∈ ns <;> simp [HeadExpr.roundAtoms, roundCodeEnv, HeadExpr.instantiate, ha]
    | sec | retract => rfl
  | app f x hf hx => simp only [HeadExpr.roundAtoms, HeadExpr.instantiate, hf, hx]

theorem HeadExpr.roundAtoms_cost (fuel : Nat) (ns : List Nat) (t : HeadExpr Atom) (env : Atom → Code) :
    CostDemand fuel (t.instantiate env) ((HeadExpr.roundAtoms ns t).instantiate env) := by
  rw [HeadExpr.instantiate_roundAtoms]
  apply CostDemand.eval
  intro a
  cases a with
  | rigid a =>
    change CostDemand fuel (env (.rigid a)) (if a ∈ ns then .top else env (.rigid a))
    by_cases ha : a ∈ ns
    · simpa only [ha, ite_true] using CostDemand.top fuel (env (.rigid a))
    · simpa only [ha, ite_false] using CostDemand.refl fuel (env (.rigid a))
  | sec | retract => exact CostDemand.refl _ _

theorem HeadExpr.roundAtoms_instantiate_eta {next used : Nat} {t : HeadExpr Atom}
    (ht : LiveAt (next + used) (HeadExpr.toNominal t)) (env : Atom → Code) (args : List Code) :
    (HeadExpr.roundAtoms (etaNames next used) t).instantiate (etaEnvironment env next args) =
      (HeadExpr.roundAtoms (etaNames next used) t).instantiate env := by
  induction t with
  | const => rfl
  | var a =>
    cases ht with
    | atom _ ha =>
      cases a with
      | rigid a =>
        change a < next + used at ha
        by_cases h : a < next
        · have hn : a ∉ etaNames next used := fun hm => Nat.not_le_of_lt h (mem_etaNames.mp hm).1
          simp only [HeadExpr.roundAtoms, hn, ite_false, HeadExpr.instantiate,
            etaEnvironment_agree env next args (.rigid a) h]
        · have hm : a ∈ etaNames next used := mem_etaNames.mpr ⟨Nat.le_of_not_gt h, ha⟩
          simp only [HeadExpr.roundAtoms, hm, ite_true, HeadExpr.instantiate]
      | sec | retract => rfl
  | app f x hf hx =>
    cases ht with
    | app htf htx =>
      simp only [HeadExpr.roundAtoms, HeadExpr.instantiate, hf htf, hx htx]

end Hstar.GenericABind
