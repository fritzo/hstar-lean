module

public import Hstar.GenericABindDynamicHead
public import Hstar.CostDemand

/-! A replay retains the concrete arguments consumed by nominal η
expansion and the exact code of each exposed field. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

abbrev CodeAssignment := Atom → Code

def CodeAssignment.Admissible (env : CodeAssignment) : Prop :=
  ∀ a, Algebra.Admissible (ofCode (env (.retract a))) (ofCode (env (.sec a)))

def CodeAssignment.rigid (env : CodeAssignment) (name : Nat) (c : Code) : CodeAssignment :=
  fun a => if a = .rigid name then c else env a

theorem CodeAssignment.rigid_agree (env : CodeAssignment) (name : Nat) (c : Code)
    (a : Atom) (ha : a.index < name) : env.rigid name c a = env a := by
  have hn : a ≠ .rigid name := by
    intro he
    subst a
    exact Nat.lt_irrefl name ha
  simp only [CodeAssignment.rigid, hn, ite_false]

theorem CodeAssignment.rigid_admissible {env : CodeAssignment} (h : env.Admissible)
    (name : Nat) (c : Code) : (env.rigid name c).Admissible := by
  intro a
  simpa [CodeAssignment.rigid] using h a

def CodeAssignment.choose (env : CodeAssignment) (name : Nat) (p : PairChoice) : CodeAssignment
  | .rigid a => env (.rigid a)
  | .retract a => if a = name then p.codes.1 else env (.retract a)
  | .sec a => if a = name then p.codes.2 else env (.sec a)

theorem CodeAssignment.choose_agree (env : CodeAssignment) (name : Nat) (p : PairChoice)
    (a : Atom) (ha : a.index < name) : env.choose name p a = env a := by
  cases a with
  | rigid => rfl
  | retract a | sec a =>
    have hn : a ≠ name := Nat.ne_of_lt ha
    simp only [CodeAssignment.choose, hn, ite_false]

theorem CodeAssignment.choose_admissible {env : CodeAssignment} (h : env.Admissible)
    (name : Nat) (p : PairChoice) : (env.choose name p).Admissible := by
  intro a
  by_cases he : a = name
  · simpa only [CodeAssignment.choose, he, ite_true] using p.codes_admissible
  · simpa only [CodeAssignment.choose, he, ite_false] using h a

inductive AssignedCode (ps : List PairChoice) (env : CodeAssignment) : Expr 0 → Code → Prop where
  | code (c : Code) : AssignedCode ps env (.code c) c
  | atom (a : Atom) : AssignedCode ps env (.atom a) (env a)
  | constructorCode : AssignedCode ps env genericA (.ofTerm (PairChoice.joinTerm ps))
  | app {f x c d} : AssignedCode ps env f c → AssignedCode ps env x d →
      AssignedCode ps env (.app f x) (.app c d)

theorem AssignedCode.change {ps : List PairChoice} {env env' : CodeAssignment}
    {t : Expr 0} {c : Code} (h : AssignedCode ps env t c) {next : Nat}
    (ht : LiveAt next t) (agree : ∀ a, a.index < next → env' a = env a) :
    AssignedCode ps env' t c := by
  induction h with
  | code c => exact .code c
  | atom a =>
    cases ht with
    | atom _ ha => rw [← agree a ha]; exact .atom a
  | constructorCode => exact .constructorCode
  | app _ _ hf hx =>
    cases ht with
    | app htf htx => exact .app (hf htf) (hx htx)

theorem AssignedCode.change_stack {ps : List PairChoice} {env env' : CodeAssignment}
    {args : List (Expr 0)} {cs : List Code} (h : List.Forall₂ (AssignedCode ps env) args cs) {next : Nat}
    (ht : LiveStack next args) (agree : ∀ a, a.index < next → env' a = env a) :
    List.Forall₂ (AssignedCode ps env') args cs := by
  induction h with
  | nil => exact .nil
  | cons hx hs ih => exact .cons (hx.change ht.head agree) (ih ht.tail)

theorem AssignedCode.round {ps : List PairChoice} {env : CodeAssignment}
    {t : Expr 0} {c : Code} (h : AssignedCode ps env t c) (ns : List Nat) (fuel : Nat) :
    ∃ d : Code, AssignedCode ps env (t.round ns) d ∧ CostDemand fuel c d := by
  induction h with
  | code c => exact ⟨c, .code _, CostDemand.refl _ _⟩
  | atom a =>
    cases a with
    | rigid a =>
      by_cases ha : a ∈ ns
      · exact ⟨.top, by simp only [Expr.round, ha, ite_true]; exact .code _, CostDemand.top _ _⟩
      · exact ⟨_, by simp only [Expr.round, ha, ite_false]; exact .atom _, CostDemand.refl _ _⟩
    | retract | sec => exact ⟨_, .atom _, CostDemand.refl _ _⟩
  | constructorCode => exact ⟨_, .constructorCode, CostDemand.refl _ _⟩
  | app _ _ hf hx =>
    obtain ⟨f, hpf, hcf⟩ := hf
    obtain ⟨x, hpx, hcx⟩ := hx
    exact ⟨.app f x, .app hpf hpx, hcf.app hcx⟩

structure AtomReplay (ps : List PairChoice) (env : CodeAssignment) (next budget : Nat)
    (pad : List Code) (h : Head) where
  atom : Atom
  atom_eq : h.atom = some atom
  target : CodeAssignment
  admissible : target.Admissible
  agrees : ∀ a, a.index < next → target a = env a
  used : List Code
  rest : List Code
  pad_eq : pad = used ++ rest
  binders : List.Forall₂ (fun a c => target (.rigid a) = c) h.binders used
  fields : List Code
  projected : List.Forall₂ (AssignedCode ps target) h.args fields
  cost : Nat
  cost_le : cost ≤ budget
  run : Within cost (target atom) (fields ++ rest)

/-- A replay either retains a concrete residual or exposes a head that
already separates it from every pre-existing rigid and section. -/
def ReplayResult (ps : List PairChoice) (env : CodeAssignment) (next budget : Nat)
    (pad : List Code) (h : Head) : Prop :=
  (h.atom = none ∨ ∃ a, next ≤ a ∧ h.atom = some (.rigid a)) ∨
    Nonempty (AtomReplay ps env next budget pad h)

theorem ReplayResult.weaken {ps : List PairChoice} {env : CodeAssignment} {next n m : Nat}
    {pad : List Code} {h : Head} (hr : ReplayResult ps env next n pad h) (hm : n ≤ m) :
    ReplayResult ps env next m pad h := by
  unfold ReplayResult at hr ⊢
  rcases hr with h | hr
  · exact Or.inl h
  · obtain ⟨r⟩ := hr
    refine Or.inr ⟨?_⟩
    exact { r with cost_le := Nat.le_trans r.cost_le hm }

theorem ReplayResult.lower {ps : List PairChoice} {env env' : CodeAssignment}
    {next later budget : Nat} {pad : List Code} {h : Head}
    (hr : ReplayResult ps env' later budget pad h) (ht : next ≤ later)
    (he : ∀ a, a.index < next → env' a = env a) : ReplayResult ps env next budget pad h := by
  unfold ReplayResult at hr ⊢
  rcases hr with (h | ⟨a, ha, hh⟩) | hr
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨a, Nat.le_trans ht ha, hh⟩)
  · obtain ⟨r⟩ := hr
    refine Or.inr ⟨?_⟩
    exact { r with agrees := fun a ha => (r.agrees a (Nat.lt_of_lt_of_le ha ht)).trans (he a ha) }

theorem ReplayResult.withBinder {ps : List PairChoice} {env : CodeAssignment}
    {next budget : Nat} {code : Code} {pad : List Code} {h : Head}
    (hr : ReplayResult ps (env.rigid next code) (next + 1) budget pad h) :
    ReplayResult ps env next budget (code :: pad) (h.withBinder next) := by
  unfold ReplayResult at hr ⊢
  rcases hr with (hn | ⟨a, ha, hh⟩) | hr
  · exact Or.inl (Or.inl hn)
  · exact Or.inl (Or.inr ⟨a, Nat.le_trans (Nat.le_succ _) ha, hh⟩)
  · obtain ⟨r⟩ := hr
    refine Or.inr ⟨?_⟩
    refine { r with
      agrees := fun a ha => (r.agrees a (Nat.lt_succ_of_lt ha)).trans (env.rigid_agree next code a ha)
      used := code :: r.used
      pad_eq := congrArg (code :: ·) r.pad_eq
      binders := .cons ?_ r.binders }
    have h := r.agrees (.rigid next) (Nat.lt_succ_self _)
    simpa only [CodeAssignment.rigid, ite_true] using h

def replayLimit (t : Expr 0) (fuel : Nat) : Nat :=
  match t with
  | .atom _ => fuel
  | _ => fuel - 1

theorem replayLimit_le (t : Expr 0) (fuel : Nat) : replayLimit t fuel ≤ fuel := by
  cases t <;> simp only [replayLimit, Nat.sub_le, Nat.le_refl]

def ReplayAt (fuel : Nat) : Prop :=
  ∀ (ps : List PairChoice) (env : CodeAssignment), env.Admissible →
    ∀ (next : Nat) (t : Expr 0) (c : Code) (args : List (Expr 0)) (cs pad : List Code),
      LiveAt next t → LiveStack next args → AssignedCode ps env t c →
      List.Forall₂ (AssignedCode ps env) args cs →
      Within fuel c (cs ++ pad) →
      ∃ last h, Exposes next t args last h ∧ ReplayResult ps env next (replayLimit t fuel) pad h

end Hstar.GenericABind
