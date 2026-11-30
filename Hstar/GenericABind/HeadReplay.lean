module

public import Hstar.GenericABind.Projection
public import Hstar.GenericABind.DynamicHead

/-! A replay retains the concrete arguments consumed by nominal η
expansion and the exact code of each exposed field. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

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

def ScopedAssignedCode (extra : ProjectionExtension) (ps : List PairChoice) (env : CodeAssignment) (t : Expr 0) (c : Code) : Prop :=
  ∃ p, ScopedCodeProjection extra ps env t p ∧ p.instantiate Fin.elim0 = c

abbrev AssignedCode := ScopedAssignedCode ProjectionExtension.empty

namespace ScopedAssignedCode

theorem ofProjection {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} {t : Expr 0}
    {p : HeadExpr (Fin 0)} (h : ScopedCodeProjection extra ps env t p) : ScopedAssignedCode extra ps env t (p.instantiate Fin.elim0) :=
  ⟨p, h, rfl⟩

theorem code {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} (c : Code) :
    ScopedAssignedCode extra ps env (.code c) c := ofProjection (.code c)

theorem atom {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} (a : Atom) :
    ScopedAssignedCode extra ps env (.atom a) (env a) := ofProjection (.atom a)

theorem constructorCode {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} :
    ScopedAssignedCode extra ps env genericA (pairChoiceCode ps) := by
  have h := ScopedCodeProjection.constructorCode (extra := extra) (ps := ps) (env := env) 0
  rw [Expr.rename_closed_zero] at h
  exact ofProjection h

theorem app {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} {f x : Expr 0} {c d : Code}
    (hf : ScopedAssignedCode extra ps env f c) (hx : ScopedAssignedCode extra ps env x d) :
    ScopedAssignedCode extra ps env (.app f x) (.app c d) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hx
  exact ofProjection (.app hp hq)

theorem change {extra : ProjectionExtension} {ps : List PairChoice} {env env' : CodeAssignment}
    {t : Expr 0} {c : Code} (h : ScopedAssignedCode extra ps env t c) {next : Nat}
    (hbase : extra.base ≤ next) (ht : LiveAt next t) (agree : ∀ a, a.index < next → env' a = env a) :
    ScopedAssignedCode extra ps env' t c := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ofProjection (hp.change hbase ht agree)

theorem change_stack {extra : ProjectionExtension} {ps : List PairChoice} {env env' : CodeAssignment}
    {args : List (Expr 0)} {cs : List Code} (h : List.Forall₂ (ScopedAssignedCode extra ps env) args cs) {next : Nat}
    (hbase : extra.base ≤ next) (ht : LiveStack next args) (agree : ∀ a, a.index < next → env' a = env a) :
    List.Forall₂ (ScopedAssignedCode extra ps env') args cs := by
  induction h with
  | nil => exact .nil
  | cons hx hs ih => exact .cons (hx.change hbase ht.head agree) (ih ht.tail)

theorem round {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment}
    {t : Expr 0} {c : Code} (h : ScopedAssignedCode extra ps env t c) (ns : List Nat) (hn : ∀ a ∈ ns, extra.base ≤ a) (fuel : Nat) :
    ∃ d : Code, ScopedAssignedCode extra ps env (t.round ns) d ∧ CostDemand fuel c d := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, hd⟩ := hp.round ns hn fuel
  exact ⟨_, ofProjection hq, hd.instantiate Fin.elim0⟩

theorem embed {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment}
    {t : Expr 0} {c : Code} (h : AssignedCode ps env t c) :
    ScopedAssignedCode extra ps env t c := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ofProjection hp.embed

theorem primitive {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment}
    {t : Expr 0} {c : Code} (h : extra.project ps env t c) :
    ScopedAssignedCode extra ps env t c := by
  have hp := ScopedCodeProjection.primitive (n := 0) h
  rw [Expr.rename_closed_zero] at hp
  exact ofProjection hp

end ScopedAssignedCode

inductive HeadProjection (extra : ProjectionExtension) (ps : List PairChoice) (env : CodeAssignment) : Expr 0 → Code → Prop where
  | code (c : Code) : HeadProjection extra ps env (.code c) c
  | atom (a : Atom) : HeadProjection extra ps env (.atom a) (env a)
  | constructorCode : HeadProjection extra ps env genericA (pairChoiceCode ps)
  | app {f x c d} : ScopedAssignedCode extra ps env f c → ScopedAssignedCode extra ps env x d →
      HeadProjection extra ps env (.app f x) (.app c d)
  | join {f x c d} : ScopedAssignedCode extra ps env f c → ScopedAssignedCode extra ps env x d →
      HeadProjection extra ps env (.join f x) (.app (.app .j c) d)
  | lam {t : Expr 1} {p} : ScopedCodeProjection extra ps env t p →
      HeadProjection extra ps env t.lam (p.abstract.instantiate Fin.elim0)
  | bind {t : Expr 2} {p} : ScopedCodeProjection extra ps env t p →
      HeadProjection extra ps env t.bind (.app (pairChoiceCode ps) (p.abstract.abstract.instantiate Fin.elim0))

private theorem ScopedCodeProjection.head {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} {n : Nat}
    {t : Expr n} {p : HeadExpr (Fin n)} (h : ScopedCodeProjection extra ps env t p) :
    ∀ e : n = 0, ∀ inst : Fin n → Code,
      HeadProjection extra ps env (e ▸ t) (p.instantiate inst) ∨
        extra.project ps env (e ▸ t) (p.instantiate inst) := by
  induction h with
  | var i => rintro rfl; exact Fin.elim0 i
  | code c => rintro rfl _; exact Or.inl (.code c)
  | atom a => rintro rfl _; exact Or.inl (.atom a)
  | constructorCode n =>
    rintro rfl _
    rw [Expr.rename_closed_zero]
    exact Or.inl (.constructorCode)
  | app hf hx _ _ =>
    rintro rfl inst
    have he : inst = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst inst
    exact Or.inl (.app (.ofProjection hf) (.ofProjection hx))
  | join hf hx _ _ =>
    rintro rfl inst
    have he : inst = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst inst
    exact Or.inl (.join (.ofProjection hf) (.ofProjection hx))
  | lam ht _ =>
    rintro rfl inst
    have he : inst = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst inst
    exact Or.inl (.lam ht)
  | bind ht _ =>
    rintro rfl inst
    have he : inst = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst inst
    exact Or.inl (.bind ht)
  | frozen _ ih =>
    rintro rfl _
    rw [Expr.rename_closed_zero]
    exact ih rfl Fin.elim0

  | primitive h =>
    rintro rfl _
    rw [Expr.rename_closed_zero]
    exact Or.inr h

theorem ScopedAssignedCode.head {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} {t : Expr 0} {c : Code}
    (h : ScopedAssignedCode extra ps env t c) : HeadProjection extra ps env t c ∨ extra.project ps env t c := by
  obtain ⟨p, hp, rfl⟩ := h
  exact hp.head rfl Fin.elim0

theorem HeadProjection.embed {extra : ProjectionExtension} {ps : List PairChoice}
    {env : CodeAssignment} {t : Expr 0} {c : Code}
    (h : HeadProjection ProjectionExtension.empty ps env t c) : HeadProjection extra ps env t c := by
  cases h with
  | code c => exact .code c
  | atom a => exact .atom a
  | constructorCode => exact .constructorCode
  | app hf hx => exact .app hf.embed hx.embed
  | join hf hx => exact .join hf.embed hx.embed
  | lam ht => exact .lam ht.embed
  | bind ht => exact .bind ht.embed

theorem ScopedCodeProjection.beta {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment}
    {t : Expr 1} {p : HeadExpr (Fin 1)} {x : Expr 0} {c : Code}
    (h : ScopedCodeProjection extra ps env t p) (hx : ScopedAssignedCode extra ps env x c) :
    ScopedAssignedCode extra ps env (t.beta x) (p.instantiate (Fin.cases c Fin.elim0)) := by
  obtain ⟨q, hq, rfl⟩ := hx
  have harg : ∀ i : Fin 1, ScopedCodeProjection extra ps env x
      (.const (q.instantiate Fin.elim0)) := by
    intro i
    simpa only [Expr.rename_closed_zero] using
      (ScopedCodeProjection.frozen (n := 0) hq)
  have hb := ScopedAssignedCode.ofProjection (h.subst (fun _ => x) (fun _ => .inr _) harg)
  rw [HeadExpr.instantiate_subst] at hb
  have he : (fun _ : Fin 1 => q.instantiate Fin.elim0) = Fin.cases (q.instantiate Fin.elim0) Fin.elim0 :=
    funext (fun i => Fin.cases rfl (fun j => Fin.elim0 j) i)
  simpa only [Expr.beta, HeadExpr.Leaf.expr, Sum.elim_inr, HeadExpr.instantiate, he] using hb

theorem ScopedCodeProjection.openPair {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment}
    {t : Expr 2} {p : HeadExpr (Fin 2)} (h : ScopedCodeProjection extra ps env t p) (a : Nat) :
    ScopedAssignedCode extra ps env (t.openPair a)
      (p.instantiate (Fin.cases (env (.sec a)) (Fin.cases (env (.retract a)) Fin.elim0))) := by
  let σ : Fin 2 → Expr 0 := Fin.cases (.atom (.sec a)) (fun _ => .atom (.retract a))
  let cs : Fin 2 → Code := Fin.cases (env (.sec a)) (Fin.cases (env (.retract a)) Fin.elim0)
  have harg : ∀ i : Fin 2, ScopedCodeProjection extra ps env (σ i) (.const (cs i)) := by
    intro i
    exact Fin.cases (.atom _) (fun j => Fin.cases (.atom _) (fun k => Fin.elim0 k) j) i
  have hb := ScopedAssignedCode.ofProjection (h.subst σ (fun i => .inr (cs i)) harg)
  rwa [HeadExpr.instantiate_subst] at hb

structure AtomReplay (extra : ProjectionExtension) (ps : List PairChoice) (env : CodeAssignment) (next budget : Nat)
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
  projected : List.Forall₂ (ScopedAssignedCode extra ps target) h.args fields
  cost : Nat
  cost_le : cost ≤ budget
  run : Within cost (target atom) (fields ++ rest)

/-- A replay either retains a concrete residual or exposes a head that
already separates it from every pre-existing rigid and section. -/
def ReplayResult (extra : ProjectionExtension) (ps : List PairChoice) (env : CodeAssignment) (next budget : Nat)
    (pad : List Code) (h : Head) : Prop :=
  (h.atom = none ∨ ∃ a, next ≤ a ∧ h.atom = some (.rigid a)) ∨
    Nonempty (AtomReplay extra ps env next budget pad h)

theorem ReplayResult.weaken {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment} {next n m : Nat}
    {pad : List Code} {h : Head} (hr : ReplayResult extra ps env next n pad h) (hm : n ≤ m) :
    ReplayResult extra ps env next m pad h := by
  unfold ReplayResult at hr ⊢
  rcases hr with h | hr
  · exact Or.inl h
  · obtain ⟨r⟩ := hr
    refine Or.inr ⟨?_⟩
    exact { r with cost_le := Nat.le_trans r.cost_le hm }

theorem ReplayResult.lower {extra : ProjectionExtension} {ps : List PairChoice} {env env' : CodeAssignment}
    {next later budget : Nat} {pad : List Code} {h : Head}
    (hr : ReplayResult extra ps env' later budget pad h) (ht : next ≤ later)
    (he : ∀ a, a.index < next → env' a = env a) : ReplayResult extra ps env next budget pad h := by
  unfold ReplayResult at hr ⊢
  rcases hr with (h | ⟨a, ha, hh⟩) | hr
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨a, Nat.le_trans ht ha, hh⟩)
  · obtain ⟨r⟩ := hr
    refine Or.inr ⟨?_⟩
    exact { r with agrees := fun a ha => (r.agrees a (Nat.lt_of_lt_of_le ha ht)).trans (he a ha) }

theorem ReplayResult.withBinder {extra : ProjectionExtension} {ps : List PairChoice} {env : CodeAssignment}
    {next budget : Nat} {code : Code} {pad : List Code} {h : Head}
    (hr : ReplayResult extra ps (env.rigid next code) (next + 1) budget pad h) :
    ReplayResult extra ps env next budget (code :: pad) (h.withBinder next) := by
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

/-- When an empty nominal stack exposes a nonempty spine, replay
reserves the application step used to reconstruct a section call. -/
def replayLimit (args : List (Expr 0)) (h : Head) (fuel : Nat) : Nat :=
  if args.isEmpty && !h.args.isEmpty then fuel - 1 else fuel

theorem replayLimit_le (args : List (Expr 0)) (h : Head) (fuel : Nat) :
    replayLimit args h fuel ≤ fuel := by
  unfold replayLimit
  split <;> omega

theorem sub_le_replayLimit (args : List (Expr 0)) (h : Head) (fuel : Nat) :
    fuel - 1 ≤ replayLimit args h fuel := by
  unfold replayLimit
  split <;> omega

theorem le_replayLimit_of_lt {k fuel : Nat} (hk : k < fuel) (args : List (Expr 0)) (h : Head) :
    k ≤ replayLimit args h fuel :=
  Nat.le_trans (show k ≤ fuel - 1 by omega) (sub_le_replayLimit args h fuel)

def ReplayOn (extra : ProjectionExtension) (fuel : Nat)
    (accepts : List PairChoice → CodeAssignment → Expr 0 → Code → Prop) : Prop :=
  ∀ (ps : List PairChoice) (env : CodeAssignment), env.Admissible →
    ∀ (next : Nat) (t : Expr 0) (c : Code) (args : List (Expr 0)) (cs pad : List Code),
      extra.base ≤ next → LiveAt next t → LiveStack next args → accepts ps env t c →
      List.Forall₂ (ScopedAssignedCode extra ps env) args cs →
      Within fuel c (cs ++ pad) →
      ∃ last h, Exposes next t args last h ∧ ReplayResult extra ps env next (replayLimit args h fuel) pad h

abbrev ReplayAt (extra : ProjectionExtension) (fuel : Nat) :=
  ReplayOn extra fuel (ScopedAssignedCode extra)

abbrev OrdinaryReplayAt (extra : ProjectionExtension) (fuel : Nat) :=
  ReplayOn extra fuel (HeadProjection extra)

abbrev PrimitiveReplayAt (extra : ProjectionExtension) (fuel : Nat) :=
  ReplayOn extra fuel extra.project

end Hstar.GenericABind
