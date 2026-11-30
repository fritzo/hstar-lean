module

public import Hstar.Plotkin.Algebraic

/-!
# Plotkin's existential

Plotkin needs a new constant `EXISTS : (iota -> o) -> o`, the best continuous
approximation to the existential quantifier. In SKJ it is one line:

    EXISTS = \g. each (\c. g c K BOT) | g BOT BOT F
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open Observation Observation.Behavior OmegaCompletePartialOrder Ty
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda

/-- The argument type of `EXISTS`. -/
abbrev predTy : Ty := .arr .iota .o

/-- A predicate applied to a partial code. -/
def pt (f : predTy.dom) (x : Part Term) : Part Bool := ap (a := .iota) (b := .o) f x

open Classical in
/-- Plotkin's `EXISTS`: `ff` if `f BOT = ff`, `tt` if `f n = tt` for some `n`, else BOT. -/
def existsFun (f : predTy.dom) : Part Bool :=
  if false ∈ (pt f Part.none) then Part.some false
  else if ∃ t : Term, true ∈ (pt f (Part.some t)) then Part.some true
  else Part.none

theorem pred_false {f : predTy.dom} (h : false ∈ pt f Part.none) (t : Term) :
    false ∈ pt f (Part.some t) :=
  ap_mono (a := .iota) (b := .o) f (d := (Part.none : Part Term)) (e := (Part.some t : Part Term))
    (fun v hv => absurd hv (Part.notMem_none v)) _ h

theorem pred_not_true {f : predTy.dom} (h : false ∈ pt f Part.none) (t : Term)
    (ht : true ∈ pt f (Part.some t)) : False := by
  cases Part.mem_unique ht (pred_false h t)

theorem mem_existsFun {f : predTy.dom} {v : Bool} : v ∈ existsFun f ↔
    (v = false ∧ false ∈ (pt f Part.none)) ∨
      (v = true ∧ ∃ t : Term, true ∈ (pt f (Part.some t))) := by
  unfold existsFun
  split_ifs with h1 h2
  · constructor
    · intro hv
      exact Or.inl ⟨Part.mem_some_iff.mp hv, h1⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, t, ht⟩)
      · exact Part.mem_some _
      · exact (pred_not_true h1 t ht).elim
  · constructor
    · intro hv
      exact Or.inr ⟨Part.mem_some_iff.mp hv, h2⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, _⟩)
      · exact absurd h h1
      · exact Part.mem_some _
  · constructor
    · intro hv
      exact absurd hv (Part.notMem_none v)
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact absurd h h1
      · exact absurd h h2

theorem existsFun_mono : Monotone existsFun := by
  intro f g hfg v hv
  refine mem_existsFun.mpr ?_
  rcases mem_existsFun.mp hv with ⟨rfl, h⟩ | ⟨rfl, t, h⟩
  · exact Or.inl ⟨rfl, (le_arr.mp hfg _ : pt f _ ≤ pt g _) _ h⟩
  · exact Or.inr ⟨rfl, t, (le_arr.mp hfg _ : pt f _ ≤ pt g _) _ h⟩

theorem mem_pt_ωSup {c : Chain predTy.dom} {x : Part Term} {v : Bool}
    (h : v ∈ pt (ωSup c) x) : ∃ i, v ∈ pt (c i) x := by
  have h' : v ∈ (ωSup (c.map (evalAt (a := .iota) (b := .o) x)) : Part Bool) := h
  obtain ⟨i, hi⟩ := (Part.mem_ωSup v _).mp h'
  refine ⟨i, ?_⟩
  have hc : pt (c i) x = Part.some v := hi.symm
  rw [hc]
  exact Part.mem_some v

/-- Plotkin's `EXISTS`, as an element of his model. -/
def existsEl : (Ty.arr predTy .o).dom :=
  mkC existsFun existsFun_mono fun c z hz => by
    intro v hv
    change v ∈ existsFun (ωSup c) at hv
    rcases mem_existsFun.mp hv with ⟨rfl, h⟩ | ⟨rfl, t, h⟩
    · obtain ⟨i, hi⟩ := mem_pt_ωSup h
      exact hz i _ (mem_existsFun.mpr (Or.inl ⟨rfl, hi⟩))
    · obtain ⟨i, hi⟩ := mem_pt_ωSup h
      exact hz i _ (mem_existsFun.mpr (Or.inr ⟨rfl, t, hi⟩))

/-- `\g c. g c K BOT`. -/
def existsProbe : Behavior := lam2 (v1 ⋆ v0 ⋆ cst kB ⋆ cst ⊥)

/-- `EXISTS = \g. each (\c. g c K BOT) | g BOT BOT F`. -/
def existsB : Behavior := lam1
  (.const .j ⋆ (cst each ⋆ (cst existsProbe ⋆ v0))
    ⋆ (v0 ⋆ cst ⊥ ⋆ cst ⊥ ⋆ cst falseSelector))

theorem existsB_apply (g : Behavior) :
    app existsB g = app each (app existsProbe g) ⊔ app (app (app g ⊥) ⊥) falseSelector := by
  unfold existsB
  simp only [lam1_apply, Algebra.eval, eval_cst]
  change app (app (Algebra.denote .j) _) _ = _
  rw [j_apply]
  rfl

theorem boolCode_true : boolCode.val (Part.some true) = kB :=
  boolCode.val_of_mem (Part.mem_some true)

theorem boolCode_false : boolCode.val (Part.some false) = falseSelector :=
  boolCode.val_of_mem (Part.mem_some false)

theorem boolCode_none : boolCode.val Part.none = ⊥ := boolCode.val_of_not_dom (by simp)

open Classical in
/-- PL3: a one-line join term realizes Plotkin's existential. -/
theorem exists_realizes : Realizes (.arr predTy .o) existsEl existsB := by
  intro f g hg
  change app existsB g = boolCode.val (existsFun f)
  have hval (x : Part Term) (u : Behavior) (hu : u = termCode.val x) :
      app g u = boolCode.val (pt f x) := hg x u hu
  have hbot := hval Part.none ⊥ termCode_none.symm
  have hnum (t : Term) := hval (Part.some t) (quote t) (termCode_some t).symm
  have hprobe (t : Term) : app (app existsProbe g) (quote t) =
      app (app (boolCode.val (pt f (Part.some t))) kB) ⊥ := by
    rw [← hnum]
    unfold existsProbe; beta
  have hb (d : Part Bool) : app (app (boolCode.val d) kB) ⊥ =
      if true ∈ d then kB else ⊥ := by
    rcases Part.eq_none_or_eq_some d with rfl | ⟨v, rfl⟩
    · simp [boolCode_none, bot_apply]
    · cases v
      · simp [boolCode_false, falseSelector_apply]
      · simp [boolCode_true, kB_apply]
  have hf (d : Part Bool) : app (app (boolCode.val d) ⊥) falseSelector =
      if false ∈ d then falseSelector else ⊥ := by
    rcases Part.eq_none_or_eq_some d with rfl | ⟨v, rfl⟩
    · simp [boolCode_none, bot_apply]
    · cases v
      · simp [boolCode_false, falseSelector_apply]
      · simp [boolCode_true, kB_apply]
  rw [existsB_apply, hbot, hf]
  unfold existsFun
  split_ifs with h1 h2
  · have : app each (app existsProbe g) ≤ ⊥ := each_le.mpr fun t => by
      rw [hprobe, hb, ite_eq_right fun ht => pred_not_true h1 t ht]
    rw [le_bot_iff.mp this, bot_sup_eq, boolCode_false]
  · obtain ⟨t, ht⟩ := h2
    have hup : app each (app existsProbe g) ≤ kB := each_le.mpr fun u => by
      rw [hprobe, hb]
      split_ifs
      · exact le_rfl
      · exact _root_.bot_le
    have hlo : kB ≤ app each (app existsProbe g) := by
      have := le_each (app existsProbe g) t
      rwa [hprobe, hb, ite_eq_left ht] at this
    rw [le_antisymm hup hlo, sup_bot_eq, boolCode_true]
  · have : app each (app existsProbe g) ≤ ⊥ := each_le.mpr fun t => by
      rw [hprobe, hb, ite_eq_right fun ht => h2 ⟨t, ht⟩]
    rw [le_bot_iff.mp this, bot_sup_eq, boolCode_none]

end Hstar.PlotkinFlat
