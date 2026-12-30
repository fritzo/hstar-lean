module

public import Hstar.Oracle.OmegaIteration
public import Hstar.Oracle.OmegaSentence
import Hstar.Oracle.KernelPower

/-! # A single closed assertion for iterated model reflection

The new assertion asks for models along every well-founded relation
on generated data. Both relation coding and the induction test allow
arbitrary completed parameters.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega.Iteration
open Shallow.Basis (hd_pair tl_pair)
open Program (left right)
open Check (over_iff)
local notation "BOT" => embed (⊥ : Behavior)

def graph (u : Completion) (b a : ℕ) := app (app u (digit b)) (digit a) = BOT

theorem any_graph (r : ℕ → ℕ → Prop) : ∃ u, graph u = r := by
  obtain ⟨u,hu⟩ := tabulate fun b => Kernel.reprSet {a | r b a}
  refine ⟨u,funext fun b => funext fun a => propext ?_⟩
  rw [graph,hu,digit_eq a]
  change a ∈ Kernel.extent (Kernel.reprSet {a | r b a}) ↔ _
  rw [Kernel.extent_repr]
  rfl

def inductionTest (u f : Completion) := (Check.over fun a => (Check.over fun b => app (app u b) a = BOT → app f b = BOT) →
    app f a = BOT) → Check.over fun a => app f a = BOT

def inductiveOn (u : Completion) := ∀ f, inductionTest u f

def correct (p : Completion) :=
  ∀ u, inside p u → (∀ f, inside p f → inductionTest u f) → inductiveOn u

theorem correct_iff (p : Completion) : correct p ↔ Correct p := by
  simp only [correct,inductiveOn,inductionTest,over_iff,Correct,Progressive]

theorem inductive_iff (u : Completion) : inductiveOn u ↔ WellFounded (graph u) := by
  simp only [inductiveOn,inductionTest,over_iff]
  constructor
  · intro h
    let p := Kernel.reprSet {a | Acc (graph u) a}
    have eq (a : ℕ) : app p (digit a) = BOT ↔ Acc (graph u) a := by
      rw [digit_eq]
      change a ∈ Kernel.extent p ↔ _
      rw [show Kernel.extent p = _ from Kernel.extent_repr _]
      rfl
    refine ⟨fun a => (eq a).mp (h p (fun b ih => ?_) a)⟩
    exact (eq b).mpr (.intro b fun c u => (eq c).mp (ih c u))
  exact fun h f ih a => h.induction a ih

def test (u x t : Completion) :=
  Check.over fun a => Check.over fun i =>
    Certificate (app (app t a) i) ∧ correct (app (app t a) i) ∧ inside (app (app t a) i) x ∧
    Check.over fun b => app (app u b) a = BOT →
      inside (app (app t a) i) (app (app t b) i) ∧
      ∀ y, inside (app (app t a) i) y →
        ∃ j, number j ∧ inside (app (app t a) i) (app (app t b) j) ∧
          inside (app (app t b) j) y

theorem test_iff (u x t : Completion) : test u x t ↔ Tower (graph u) x t := by
  simp only [test,over_iff,correct_iff]
  constructor
  · intro h
    refine ⟨fun a i => (h a i).1,fun a i => (h a i).2.1,fun a i => (h a i).2.2.1,
      fun a i b z => ((h a i).2.2.2 b z).1,?_⟩
    intro a i b z y m
    obtain ⟨_,⟨j,rfl⟩,w⟩ := ((h a i).2.2.2 b z).2 y m
    exact ⟨j,w⟩
  intro h a i
  refine ⟨h.model a i,h.correct a i,h.contains a i,fun b z => ⟨h.below a i b z,?_⟩⟩
  intro y m
  obtain ⟨j,w⟩ := h.reflect a i b z y m
  exact ⟨_,⟨j,rfl⟩,w⟩

local macro "compile_tower" : tactic => `(tactic| with_reducible
  repeat' first
    | apply Phrase.conj
    | apply Phrase.imp
    | apply Phrase.all
    | apply Phrase.ex
    | apply Phrase.eq
    | apply Phrase.num
    | apply Phrase.after model
    | apply Omega.over
    | apply member
    | exact Program.id
    | exact left
    | exact right
    | exact Program.bot
    | apply Program.after left
    | apply Program.after right
    | apply Program.ap)

def guard : Phrase inductiveOn := by
  unfold inductiveOn inductionTest
  compile_tower

def beta : Phrase correct := by
  unfold correct inductiveOn inductionTest
  compile_tower

def table : Phrase (fun e => test (hd (tl e)) (tl (tl e)) (hd e)) := by
  unfold test
  compile_tower
  apply Phrase.after beta
  compile_tower

def witness : Phrase (fun e => inductiveOn (hd (tl e)) → test (hd (tl e)) (tl (tl e)) (hd e)) :=
  (guard.after (left.after right)).imp table

def claim := Work.Cover.hit witness.term

def Reflects := ∀ r : ℕ → ℕ → Prop, WellFounded r → ∀ x, ∃ t, Tower r x t

theorem claim_iff : claim.True ↔ Reflects := by
  rw [claim,Work.Cover.read,Work.Cover.property,and_iff_right witness.form.all]
  have eq (e t : Completion) : Flat.Holds (DataTerms.value witness.term) (pair t e) ↔
      (WellFounded (graph (hd e)) → Tower (graph (hd e)) (tl e) t) := by
    rw [witness.atEnv,show hd (pair t e) = t from hd_pair ..,
      show tl (pair t e) = e from tl_pair ..,inductive_iff,test_iff]
  constructor
  · intro h r hr x
    obtain ⟨u,rfl⟩ := any_graph r
    obtain ⟨t,w⟩ := h (pair u x)
    have v := (eq _ _).mp w
    rw [show hd (pair u x) = u from hd_pair ..,show tl (pair u x) = x from tl_pair ..] at v
    exact ⟨t,v hr⟩
  intro h e
  by_cases a : WellFounded (graph (hd e))
  · obtain ⟨t,w⟩ := h _ a (tl e)
    exact ⟨t,(eq _ _).mpr fun _ => w⟩
  exact ⟨BOT,(eq _ _).mpr fun v => (a v).elim⟩

theorem reflects : Reflects := fun _ h x => (iterate h x).imp fun _ u => u.1

theorem Reflects.base (r : Reflects) : Omega.Reflects := by
  intro x
  obtain ⟨t,h⟩ := r (fun _ _ => False) ⟨fun a => .intro a fun _ e => e.elim⟩ x
  exact ⟨_,h.model 0 0,h.contains 0 0⟩

def extension : Work.Block where
  rules := [Work.ground ⟨[],claim⟩]
  sound := Work.certified_cons (fun _ _ => claim_iff.mpr reflects) Work.nil

end Hstar.Observation.Completion.Reflection.Omega.Iteration
