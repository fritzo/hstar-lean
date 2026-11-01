module

public import Hstar.BohmRigidity
public import Hstar.RobustHead
public import Hstar.BohmKillingWitness

/-!
# Finite strict callback contexts

`callback hole` requires every surviving root head to be the hole, with no
further hole occurrence in its arguments. `goodAt hole position` detects a
branch that stops before a zero-based argument position, or supplies a
rigid argument there. Rigidity can count all external variables because
callback arguments contain no occurrence of the hole.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def Bohm.callback {n : Nat} (hole : Fin n) : Bohm n → Bool
  | .bot => true
  | .top => false
  | .join a b => a.callback hole && b.callback hole
  | .lam b => b.callback hole.succ
  | .kon b => b.callback hole
  | .head v args => decide (v = hole) && args.avoids hole

def Bohm.goodAt {n : Nat} (hole : Fin n) (position : Nat) : Bohm n → Bool
  | .bot | .top => false
  | .join a b => a.goodAt hole position || b.goodAt hole position
  | .lam b => b.goodAt hole.succ position
  | .kon b => b.goodAt hole position
  | .head v args => decide (v = hole) &&
      match args.elems[position]? with
      | none => true
      | some a => a.hasRigid (fun _ => true)

def Bohm.maxArgs {n : Nat} : Bohm n → Nat
  | .bot | .top => 0
  | .join a b => max a.maxArgs b.maxArgs
  | .lam b | .kon b => b.maxArgs
  | .head _ args => args.elems.length

def Bohm.robustArgs (c : Bohm 1) : Bool :=
  (List.range (c.maxArgs + 1)).all (fun position => c.goodAt 0 position)

def Bohm.fill (c : Bohm 1) (w : Behavior) : Behavior :=
  c.denote (Fin.cases w Fin.elim0)

def Bohm.Robust (c : Bohm 1) : Prop :=
  ∀ w : Behavior, w ≠ ⊥ → c.fill w ≠ ⊥

/-- A surviving branch already found at one position stops before every
position at or above the maximum branch arity. -/
theorem Bohm.goodAt_of_maxArgs_le {n : Nat} (c : Bohm n) (hole : Fin n)
    (position known : Nat) (hg : c.goodAt hole known = true)
    (hw : c.maxArgs ≤ position) : c.goodAt hole position = true := by
  cases c with
  | bot | top => cases hg
  | join a b =>
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp hg with ha | hb
    · exact Or.inl (a.goodAt_of_maxArgs_le hole position known ha
        ((Nat.le_max_left _ _).trans hw))
    · exact Or.inr (b.goodAt_of_maxArgs_le hole position known hb
        ((Nat.le_max_right _ _).trans hw))
  | lam b => exact b.goodAt_of_maxArgs_le hole.succ position known hg hw
  | kon b => exact b.goodAt_of_maxArgs_le hole position known hg hw
  | head v args =>
    have hv := (Bool.and_eq_true_iff.mp hg).1
    have hx : args.elems[position]? = none := List.getElem?_eq_none_iff.mpr hw
    simp only [Bohm.goodAt, hv, Bool.true_and, hx]

theorem Bohm.robustArgs_iff_goodAt (c : Bohm 1) :
    c.robustArgs = true ↔ ∀ position, c.goodAt 0 position = true := by
  simp only [Bohm.robustArgs, List.all_eq_true, List.mem_range]
  constructor
  · intro h position
    by_cases hp : position < c.maxArgs + 1
    · exact h position hp
    · exact c.goodAt_of_maxArgs_le 0 position 0 (h 0 (by omega)) (by omega)
  · intro h position _
    exact h position

theorem BohmArgs.avoids_of_mem {n : Nat} (args : BohmArgs n) (hole : Fin n)
    (h : args.avoids hole = true) (a : Bohm n) (ha : a ∈ args.elems) :
    a.avoids hole = true := by
  cases args with
  | nil => cases ha
  | cons b bs =>
    obtain ⟨hb, hbs⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact bs.avoids_of_mem hole hbs a ha

theorem BohmArgs.topFree_of_mem {n : Nat} (args : BohmArgs n)
    (h : args.topFree = true) (a : Bohm n) (ha : a ∈ args.elems) :
    a.topFree = true := by
  cases args with
  | nil => cases ha
  | cons b bs =>
    obtain ⟨hb, hbs⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact bs.topFree_of_mem hbs a ha

theorem Bohm.goodAt_sound {n : Nat} (c : Bohm n) (hole : Fin n) (position : Nat)
    (hc : c.callback hole = true) (hg : c.goodAt hole position = true)
    (env : Fin n → Behavior) (he : ∀ j, j ≠ hole → env j = ⊤)
    (hp : Observation.Behavior.HeadPosition (env hole) position) : c.denote env ≠ ⊥ := by
  cases c with
  | bot | top => cases hg
  | join a b =>
    obtain ⟨hca, hcb⟩ := Bool.and_eq_true_iff.mp hc
    rw [Bohm.denote_join]
    rcases Bool.or_eq_true_iff.mp hg with ha | hb
    · intro h
      exact a.goodAt_sound hole position hca ha env he hp
        ((le_sup_left.trans_eq h).antisymm _root_.bot_le)
    · intro h
      exact b.goodAt_sound hole position hcb hb env he hp
        ((le_sup_right.trans_eq h).antisymm _root_.bot_le)
  | lam b =>
    let lifted : Fin (n + 1) → Behavior := Fin.cases ⊤ env
    have hp' : Observation.Behavior.HeadPosition (lifted hole.succ) position := hp
    have hh : b.denote (Fin.cases ⊤ env) ≠ ⊥ := by
      apply b.goodAt_sound hole.succ position hc hg lifted _ hp'
      intro j
      exact Fin.cases (fun _ => rfl) (fun k hk => he k (by simpa using hk)) j
    intro h
    apply hh
    have hx := congrArg (fun f => Observation.Behavior.app f ⊤) h
    simpa only [Bohm.denote_lam_apply, Observation.Behavior.bot_apply] using hx
  | kon b =>
    have hh := b.goodAt_sound hole position hc hg env he hp
    intro h
    apply hh
    have hx := congrArg (fun f => Observation.Behavior.app f ⊤) h
    simpa only [Bohm.denote_kon_apply, Observation.Behavior.bot_apply] using hx
  | head v args =>
    obtain ⟨hv, ha⟩ := Bool.and_eq_true_iff.mp hc
    have hv' : v = hole := of_decide_eq_true hv
    subst v
    rw [Bohm.denote_head_values]
    apply hp
    cases hx : args.elems[position]? with
    | none =>
      left
      rw [BohmArgs.values_elems, List.length_map]
      exact List.getElem?_eq_none_iff.mp hx
    | some a =>
      right
      have hm : a ∈ args.elems := List.mem_of_getElem? hx
      have hr : a.hasRigid (fun _ => true) = true := by
        simpa only [Bohm.goodAt, decide_true, Bool.true_and, hx] using hg
      have hat : a.denote env = ⊤ := by
        rw [a.denote_eq_of_avoids hole (args.avoids_of_mem hole ha a hm) env
          (fun _ => ⊤) he]
        exact a.hasRigid_denote_top (fun _ => true) hr (fun _ => ⊤) (fun _ _ => rfl)
      simp only [BohmArgs.values_elems, List.getElem?_map, hx, Option.map_some, hat]

theorem Bohm.goodAt_false_bot {n : Nat} (c : Bohm n) (hole : Fin n)
    (position width : Nat) (hc : c.callback hole = true) (ht : c.topFree = true)
    (hg : c.goodAt hole position = false) (hw : c.weight ≤ width)
    (env : Fin n → Behavior)
    (he : env hole = (Bohm.killingWitness position width).denote Fin.elim0) :
    c.denote env = ⊥ := by
  cases c with
  | bot => exact Bohm.denote_bot env
  | top => cases hc
  | join a b =>
    obtain ⟨hca, hcb⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hta, htb⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨hga, hgb⟩ := Bool.or_eq_false_iff.mp hg
    change a.weight + b.weight + 1 ≤ width at hw
    rw [Bohm.denote_join,
      a.goodAt_false_bot hole position width hca hta hga (by omega) env he,
      b.goodAt_false_bot hole position width hcb htb hgb (by omega) env he, sup_idem]
  | lam b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.denote_lam_apply, Observation.Behavior.bot_apply]
    let lifted : Fin (n + 1) → Behavior := Fin.cases x env
    have he' : lifted hole.succ = (Bohm.killingWitness position width).denote Fin.elim0 := he
    exact b.goodAt_false_bot hole.succ position width hc ht hg
      (by change b.weight + 1 ≤ width at hw; omega) lifted he'
  | kon b =>
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.denote_kon_apply, Observation.Behavior.bot_apply]
    exact b.goodAt_false_bot hole position width hc ht hg
      (by change b.weight + 1 ≤ width at hw; omega) env he
  | head v args =>
    obtain ⟨hv, _⟩ := Bool.and_eq_true_iff.mp hc
    have hv' : v = hole := of_decide_eq_true hv
    subst v
    cases hx : args.elems[position]? with
    | none => simp only [Bohm.goodAt, decide_true, Bool.true_and, hx] at hg; cases hg
    | some a =>
      have hm : a ∈ args.elems := List.mem_of_getElem? hx
      have hr : a.hasRigid (fun _ => true) = false := by
        simpa only [Bohm.goodAt, decide_true, Bool.true_and, hx] using hg
      have hval : (args.values env)[position]? = some (a.denote env) := by
        simp only [BohmArgs.values_elems, List.getElem?_map, hx, Option.map_some]
      rw [Bohm.denote_head_values, he,
        Bohm.killingWitness_applyList position width (args.values env) (a.denote env) hval,
        a.hasRigid_false_bot_probe (fun _ => true) (args.topFree_of_mem ht a hm) hr env
          (by intro j hj; cases hj) width
          (a.rootBinders_le_weight.trans ((args.weight_le_of_mem a hm).trans (by
            change args.weight + 1 ≤ width at hw; omega))),
        Observation.Behavior.applyList_bot]

theorem Bohm.robustArgs_sound (c : Bohm 1) (hc : c.callback 0 = true)
    (hg : c.robustArgs = true) : c.Robust := by
  intro w hw
  obtain ⟨position, hp⟩ := Observation.Behavior.exists_headPosition hw
  let env : Fin 1 → Behavior := Fin.cases w Fin.elim0
  have hp' : Observation.Behavior.HeadPosition (env 0) position := hp
  apply c.goodAt_sound 0 position hc ((c.robustArgs_iff_goodAt.mp hg) position)
    env _ hp'
  intro j hj
  exact False.elim (hj (Subsingleton.elim _ _))

/-- Failed decisions return a closed, TOP-free, converging finite witness,
with exact bottom output rather than a bounded failure to observe it. -/
theorem Bohm.robustArgs_counterexample (c : Bohm 1) (hc : c.callback 0 = true)
    (ht : c.topFree = true) (hg : c.robustArgs = false) :
    ∃ position, position ≤ c.maxArgs ∧
      (Bohm.killingWitness position c.weight).topFree = true ∧
      (Bohm.killingWitness position c.weight).denote Fin.elim0 ≠ ⊥ ∧
      c.fill ((Bohm.killingWitness position c.weight).denote Fin.elim0) = ⊥ := by
  obtain ⟨position, hm, hp⟩ := List.all_eq_false.mp hg
  have hpos : position ≤ c.maxArgs := by
    have hh := List.mem_range.mp hm
    omega
  have hp' : c.goodAt 0 position = false := Bool.eq_false_iff.mpr hp
  exact ⟨position, hpos, Bohm.killingWitness_topFree position c.weight,
    Bohm.killingWitness_ne_bot position c.weight,
    c.goodAt_false_bot 0 position c.weight hc ht hp' le_rfl _ rfl⟩

theorem Bohm.robustArgs_complete (c : Bohm 1) (hc : c.callback 0 = true)
    (ht : c.topFree = true) (hr : c.Robust) : c.robustArgs = true := by
  cases hg : c.robustArgs with
  | true => rfl
  | false =>
    obtain ⟨position, _, _, hw, hf⟩ := c.robustArgs_counterexample hc ht hg
    exact False.elim (hr _ hw hf)

theorem Bohm.robustArgs_iff (c : Bohm 1) (hc : c.callback 0 = true)
    (ht : c.topFree = true) : c.robustArgs = true ↔ c.Robust :=
  ⟨c.robustArgs_sound hc, c.robustArgs_complete hc ht⟩

theorem Bohm.robustArgs_false_iff (c : Bohm 1) (hc : c.callback 0 = true)
    (ht : c.topFree = true) : c.robustArgs = false ↔ ¬ c.Robust := by
  rw [Bool.eq_false_iff]
  exact not_congr (c.robustArgs_iff hc ht)

end Hstar
