module

public import Hstar.KernelRun.Compiler
public import Hstar.KernelRun.Program

/-! # One formal-parameter proof covers every substitution and every future theory -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

open KernelQuote

def parameters (n : Nat) := pack n param

theorem read_open (σ : Nat → Term) (e : Open) {n : Nat} (h : size e ≤ n) :
    read σ (Reg.get (parameters n) (lower e)) = e.eval σ := by
  induction e with
  | var i => rw [lower,parameters,slot_pack param h,read_param]; rfl
  | const => exact read_code ..
  | app f x i j =>
    obtain ⟨u,v⟩ := max_le_iff.mp h
    simp only [lower,Reg.get,read,i u,j v,Expr.eval]

theorem Atom.open_spec (σ : Nat → Term) (a : Atom) {n : Nat} (h : a.width ≤ n) :
    a.eval (assignment σ (parameters n)) = a.eval σ := by
  have e (x : Open) (k : size x ≤ n) :
      x.eval (assignment σ (parameters n)) = x.eval σ :=
    (read_lower ..).symm.trans (read_open σ x k)
  cases a with
  | eq x y | le x y | nle x y =>
    obtain ⟨i,j⟩ := max_le_iff.mp h
    simp only [eval,e x i,e y j]
  | yes k x | no k x =>
    simp only [eval,e x h]

theorem Item.open_spec (s : Bundle) (σ : Nat → Term) (r : Item) {n : Nat} (h : r.width ≤ n) :
    GoodAt s σ (Reg.get (parameters n) r.reg) ↔ r.reads s σ := by
  rw [meaning]
  cases r with
  | need a => rw [reads,reads,a.open_spec σ h]
  | unlessSame p a =>
    obtain ⟨i,j⟩ := max_le_iff.mp h
    rw [reads,reads,p.open_spec σ i,a.open_spec σ j]

namespace Plan

def count (q : Plan) := max q.output.width (width q.inputs)

def target (q : Plan) := Reg.get (parameters q.count) q.rule.output

def hypothesis (n : Nat) (r : Item) : Clause :=
  ⟨[],.lit (Reg.get (parameters n) r.reg)⟩

def context (l : List Law) (q : Plan) : Theory :=
  compile l ++ q.inputs.map (hypothesis q.count)

def test (l : List Law) (q : Plan) := Claim.nle
  (ExprQuotient.matchTerm q.target ▹ db (q.context l)) .bottom

variable {l : List Law} {q : Plan}

theorem instantiate {s : Bundle} (i : base l ⊆ s)
    (d : Derives (q.context l) q.target) : q.sound s := by
  intro σ a
  have sound_at : ∀ c ∈ q.context l, Respects s c ∨
      (∀ t, GoodAt s σ (Reg.get t c.output)) := by
    intro c m
    rcases List.mem_append.mp m with m|m
    · left
      rcases List.mem_append.mp m with m|m
      · exact (List.mem_append.mp m).elim (exceptions_ok _) (Structural.ok _)
      obtain ⟨r,k,j⟩ := List.mem_flatMap.mp m
      exact Law.respects (c := r) (i (List.mem_map_of_mem k)) j
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
    exact Or.inr fun _ => (r.open_spec s σ
      (le_trans (width_mem k) (le_max_right ..))).mpr (a r k)
  have h {t} (e : Derives (q.context l) t) : GoodAt s σ t := by
    induction e with
    | fire m x _ ih => exact (sound_at _ m).elim (fun b => b σ x ih) (fun b => b x)
  have z := (ask_good s σ (parameters q.count) q.output).mp (h d)
  rwa [q.output.open_spec σ (n := q.count) (le_max_left ..)] at z

theorem checked {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b) (l : List Law) (q : Plan) :
    Proves b (q.test l) ↔ Derives (q.context l) q.target :=
  Horn.reflect i j _ _

end Plan
end Native

end Hstar.KernelRun
